import OMAReductions.R_oeis_a344146_R1_H1_R1

open Polynomial

namespace OMA.R_oeis_a344146_R1_H1_R1_H1_R1

/-- Frobenius divisibility for the lower interval of the fixed witness table. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 3600 →
    let row := OMA.R_oeis_a344146_R1_H1_R1.packedWitness.choose >>> (18 * (n - 4))
    let a := row % 64
    let b := (row >>> 6) % 64
    let c := (row >>> 12) % 64
    let f := (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X])
    0 < c ∧ c < b ∧ b < a ∧ a < n ∧ f ∣ X ^ (2 ^ n) - X

/-- Frobenius divisibility for the upper interval of the fixed witness table. -/
def H2 : Prop :=
  ∀ n : ℕ, 3600 < n → n ≤ 5000 →
    let row := OMA.R_oeis_a344146_R1_H1_R1.packedWitness.choose >>> (18 * (n - 4))
    let a := row % 64
    let b := (row >>> 6) % 64
    let c := (row >>> 12) % 64
    let f := (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X])
    0 < c ∧ c < b ∧ b < a ∧ a < n ∧ f ∣ X ^ (2 ^ n) - X

theorem main : H1 → H2 → OMA.R_oeis_a344146_R1_H1_R1.H1 := by
  intro lower upper n hlo hhi
  by_cases hn : n ≤ 3600
  · exact lower n hlo hn
  · exact upper n (Nat.lt_of_not_ge hn) hhi

end OMA.R_oeis_a344146_R1_H1_R1_H1_R1
