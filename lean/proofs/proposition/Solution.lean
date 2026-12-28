import Target
import PositiveOrbit

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨2,4,by decide,?_⟩
  intro d hd T hp ht
  obtain ⟨k,hk,hs⟩ := PositiveOrbit.polynomial d (by omega) T hp ht
  have h : d^2 ≤ d^4 := Nat.pow_le_pow_right (by omega) (by decide)
  exact ⟨k, by omega, hs⟩
