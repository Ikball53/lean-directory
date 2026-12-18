import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  have key : ∀ r a S m : Nat, m * r ≤ a * S → m * (r + a) / (S + m) ≤ a := by
    intro r a S m h
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_add, Nat.add_mul]
    have hc : a * S = S * a := Nat.mul_comm a S
    omega
  have bound : ∀ r a S m : Nat, m ≤ a * S / r → m * r ≤ a * S := by
    intro r a S m h
    exact Nat.le_trans (Nat.mul_le_mul_right r h) (Nat.div_mul_le_self (a * S) r)
  by_cases hp : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hp
    simp only [addLiq, removeLiq, hp, hr0, hr1, ite_true, Nat.zero_add,
      Nat.min_self]
    constructor
    · exact Nat.div_le_of_le_mul (Nat.le_refl _)
    · exact Nat.div_le_of_le_mul (Nat.le_refl _)
  · simp only [addLiq, removeLiq, hp, ite_false]
    rw [Nat.min_eq_left (Nat.le_add_left _ p.shares)]
    exact ⟨key p.r0 a0 p.shares _ (bound p.r0 a0 p.shares _ (Nat.min_le_left _ _)),
      key p.r1 a1 p.shares _ (bound p.r1 a1 p.shares _ (Nat.min_le_right _ _))⟩
