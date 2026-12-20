import Target
import DiceCount

open SameSizeDiceEnumeration

theorem wishpool_solution : wishpool_target_prop := by
  intro n m hn hm
  rw [coefficientCount_eq_selections]
  exact Nat.card_congr (Equiv.ofBijective (realization hm)
    ⟨realization_injective hm, realization_surjective hm⟩).symm
