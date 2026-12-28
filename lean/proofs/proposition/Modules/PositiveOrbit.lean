import Target
import Mathlib

/-
Polynomial bound on the primitivity index of a positive map.
Use an orbit of linear maps on matrices. The observation at time j inserts a
left multiplier between the j-th and (j+1)-st applications of the positive
map. An observation of zero on a positive input remains zero after every such
insertion by Cauchy-Schwarz. A linear section on the stable range extends the
orbit past the originally observed interval.
-/
open LinearMap Module
noncomputable section
namespace PositiveOrbit

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Zero observations along a finite orbit determine all subsequent observations. -/
theorem continue_zero (T : End ℂ V) (f : V →ₗ[ℂ] ℂ) (v : V)
    (h : ∀ j < finrank ℂ V, f ((T^j) v) = 0) :
    ∀ j : ℕ, f ((T^j) v) = 0 := by
  let S (n : ℕ) : Submodule ℂ V :=
    { carrier := {x | ∀ j < n, f ((T^j) x) = 0}
      add_mem' := by
        intro a b ha hb i hi
        rw [map_add, map_add, ha i hi, hb i hi, add_zero]
      zero_mem' := by intro j _; simp
      smul_mem' := by
        intro a b hb i hi
        rw [map_smul, map_smul, hb i hi, smul_zero] }
  have hle (n : ℕ) : S (n+1) ≤ S n := fun _ hx j hj => hx j (by omega)
  obtain ⟨n, hn, he⟩ : ∃ n ≤ finrank ℂ V, S (n+1) = S n := by
    by_contra! hc
    have hf (m : ℕ) (hm : m ≤ finrank ℂ V + 1) :
        finrank ℂ (S m) + m ≤ finrank ℂ V := by
      induction m with
      | zero => simpa using (S 0).finrank_le
      | succ m ih =>
        have ht := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hle m) (hc m (by omega)))
        specialize ih (by omega)
        omega
    have := hf (finrank ℂ V + 1) le_rfl
    omega
  have invariant (x : V) (hx : x ∈ S n) : T x ∈ S n := by
    rw [← he] at hx
    intro j hj
    simpa only [pow_succ, End.mul_apply] using hx (j+1) (by omega)
  have hall (k : ℕ) : (T^k) v ∈ S n := by
    induction k with
    | zero =>
      rw [pow_zero, End.one_apply]
      exact fun j hj => h j (by omega)
    | succ k ih =>
      rw [pow_succ', End.mul_apply]
      exact invariant _ ih
  intro j
  have hj := hall j
  rw [← he] at hj
  simpa using hj 0 (Nat.succ_pos n)

/-- Right division on the stabilized range works even for singular T. -/
theorem stable_section (T : End ℂ V) (D : ℕ) (hd : D = finrank ℂ V) :
    ∃ R : End ℂ V, T^(D+1) * R = T^D := by
  subst D
  let n := finrank ℂ V
  have hk : ker (T^(n+1)) = ker (T^n) :=
    End.ker_pow_eq_ker_pow_finrank_of_le (Nat.le_succ n)
  have hr : range (T^(n+1)) = range (T^n) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [pow_succ]
      exact range_comp_le_range _ _
    · have ha := finrank_range_add_finrank_ker (T^(n+1))
      have hb := finrank_range_add_finrank_ker (T^n)
      rw [hk] at ha
      omega
  let g := (T^n).codRestrict (range (T^(n+1))) (fun x => by rw [hr]; exact mem_range_self _ _)
  obtain ⟨R,hR⟩ := Module.projective_lifting_property (T^(n+1)).rangeRestrict g
    (LinearMap.range_eq_top.mp (range_rangeRestrict _))
  exact ⟨R, LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun hR x)⟩

omit [FiniteDimensional ℂ V] in
theorem advance {T R : End ℂ V} {D : ℕ} (hR : T^(D+1) * R = T^D)
    (a : ℕ) (ha : D ≤ a) : T^(a+1) * R = T^a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [add_comm D b, add_assoc, pow_add, mul_assoc, hR, pow_add]

omit [FiniteDimensional ℂ V] in
theorem retreat {T R : End ℂ V} {D : ℕ} (hR : T^(D+1) * R = T^D)
    (j a : ℕ) (ha : D ≤ a) : T^(a+j) * R^j = T^a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, pow_succ' R, ← mul_assoc, advance hR _ (by omega), ih]

theorem retract {T R : End ℂ V} {D : ℕ} (hD : D = finrank ℂ V)
    (hR : T^(D+1) * R = T^D) (j a : ℕ) (ha : D ≤ a) (x : V) :
    (T^a) ((R^j) ((T^j) x)) = (T^a) x := by
  have hp : (R^j) ((T^j) x) - x ∈ ker (T^(a+j)) := by
    rw [mem_ker, map_sub, sub_eq_zero, ← End.mul_apply, retreat hR _ _ ha,
      ← End.mul_apply, ← pow_add]
  have hk : ker (T^(a+j)) = ker (T^a) := by
    rw [End.ker_pow_eq_ker_pow_finrank_of_le (show finrank ℂ V ≤ a+j by omega),
      End.ker_pow_eq_ker_pow_finrank_of_le (show finrank ℂ V ≤ a by omega)]
  rwa [hk, mem_ker, map_sub, sub_eq_zero] at hp

def move (T R : End ℂ V) : End ℂ (End ℂ V) :=
  (LinearMap.mulLeft ℂ R).comp (LinearMap.mulRight ℂ T)

omit [FiniteDimensional ℂ V] in
theorem move_apply (T R A : End ℂ V) (j : ℕ) (x : V) :
    ((move T R ^ j) A) x = (R^j) (A ((T^j) x)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', End.mul_apply]
    change R (((move T R ^ j) A) (T x)) = _
    rw [ih, pow_succ' R, pow_succ T, End.mul_apply, End.mul_apply]

end PositiveOrbit
end

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Matrix Module
noncomputable section
namespace PositiveOrbit
variable {d : ℕ}

def evalVec (y : Fin d → ℂ) : SquareMatrix d →ₗ[ℂ] ℂ where
  toFun X := star y ⬝ᵥ X *ᵥ y
  map_add' X Y := by rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c X := by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl

theorem annihilate (f : SquareMatrix d →ₗ[ℂ] ℂ)
    (h : ∀ Z, Z.PosSemidef → 0 ≤ f Z)
    {X : SquareMatrix d} (hp : X.PosSemidef) (hx : f X = 0) (B : SquareMatrix d) :
    f (B*X) = 0 := by
  let g := PositiveLinearMap.mk₀ f (fun x hx => h x (Matrix.nonneg_iff_posSemidef.mp hx))
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hp.nonneg
  have hz : g (A*star A) = 0 := hx
  have he := PositiveLinearMap.norm_map_mul_star_le g (B*A) A
  rw [hz, norm_zero, Real.sqrt_zero, mul_zero, Matrix.mul_assoc] at he
  exact norm_eq_zero.mp (le_antisymm he (norm_nonneg _))

theorem stays_positive (T : End ℂ (SquareMatrix d))
    (hp : ∀ X, X.PosSemidef → (T X).PosSemidef)
    (j : ℕ) {Z : SquareMatrix d} (hz : Z.PosSemidef) :
    ((T^j) Z).PosSemidef := by
  induction j with
  | zero => exact hz
  | succ j ih =>
    rw [pow_succ', End.mul_apply]
    exact hp _ ih

end PositiveOrbit
end

open scoped ComplexOrder
open Matrix Module LinearMap
namespace PositiveOrbit

/-- A linear observation of a left-multiplied intermediate matrix. -/
theorem propagate {d : ℕ} (T R : End ℂ (SquareMatrix d))
    (hp : ∀ Z, Z.PosSemidef → (T Z).PosSemidef)
    (hR : T^(d^2+1) * R = T^(d^2))
    (X : SquareMatrix d) (hX : X.PosSemidef)
    (f : SquareMatrix d →ₗ[ℂ] ℂ) (hf : ∀ Z, Z.PosSemidef → 0 ≤ f Z)
    (hz : f ((T^(d^2+d^4)) X) = 0) (B : SquareMatrix d) (k : ℕ) :
    f ((T^(d^2+d^4)) ((R^k) (B*((T^k) X)))) = 0 := by
  let N := d^2+d^4
  let F : End ℂ (SquareMatrix d) →ₗ[ℂ] ℂ :=
    (f.comp (T^N)).comp (LinearMap.applyₗ X)
  have dim : finrank ℂ (End ℂ (SquareMatrix d)) = d^4 := by
    rw [Module.finrank_linearMap ℂ ℂ, Module.finrank_matrix]
    simp
    ring
  have hobs (j : ℕ) (hj : j < finrank ℂ (End ℂ (SquareMatrix d))) :
      F (((move T R)^j) (LinearMap.mulLeft ℂ B)) = 0 := by
    rw [dim] at hj
    have hn : d^2 ≤ N-j := by unfold N; omega
    have he : N-j+j=N := by unfold N; omega
    have hred : T^N * R^j = T^(N-j) := by
      simpa only [he] using retreat hR j (N-j) hn
    change f ((T^N) ((((move T R)^j) (LinearMap.mulLeft ℂ B)) X)) = 0
    rw [move_apply, ← End.mul_apply, hred, LinearMap.mulLeft_apply]
    apply annihilate (f.comp (T^(N-j))) (fun Z hZ => hf _ (stays_positive T hp _ hZ))
      (stays_positive T hp j hX) _ B
    rw [LinearMap.comp_apply, ← End.mul_apply, ← pow_add, he]
    exact hz
  have hk := continue_zero (move T R) F (LinearMap.mulLeft ℂ B) hobs k
  change f ((T^N) ((((move T R)^k) (LinearMap.mulLeft ℂ B)) X)) = 0 at hk
  rwa [move_apply, LinearMap.mulLeft_apply] at hk

theorem polynomial (d : ℕ) (hd : 0 < d) : boundsIndex d (d^2+d^4) := by
  intro T hp ht
  obtain ⟨k,hk⟩ := ht
  let N := d^2+d^4
  by_cases h : k ≤ N
  · exact ⟨k,h,hk⟩
  have hD : d^2 = finrank ℂ (SquareMatrix d) := by
    rw [Module.finrank_matrix]
    simp [pow_two]
  obtain ⟨R,hR⟩ := stable_section T (d^2) hD
  refine ⟨N,le_rfl,by unfold N; positivity,?_⟩
  intro X hX hn
  have hj : ((T^k) X).PosDef := by
    rw [End.pow_apply]
    exact hk.2 X hX hn
  rw [← End.pow_apply]
  have hA := stays_positive T hp N hX
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hA.isHermitian, ?_⟩
  intro y hy
  by_contra he
  have hz : evalVec y ((T^N) X) = 0 :=
    (eq_of_le_of_not_lt (hA.dotProduct_mulVec_nonneg y) he).symm
  let Z := (T^(k-N)) X
  let B := (T^k) Z * ((T^k) X)⁻¹
  have hB : B * (T^k) X = (T^k) Z := by
    unfold B
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hj.isUnit), Matrix.mul_one]
  have hc := propagate T R hp hR X hX (evalVec y) (fun _ hZ => hZ.dotProduct_mulVec_nonneg y)
    hz B k
  rw [hB, retract hD hR k N (by unfold N; omega)] at hc
  unfold Z at hc
  rw [← End.mul_apply, ← pow_add, Nat.add_sub_of_le (by omega : N ≤ k)] at hc
  exact (hj.dotProduct_mulVec_pos hy).ne' hc

end PositiveOrbit
