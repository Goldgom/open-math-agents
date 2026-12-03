import OMAReductions.R_oeis_a344146_R1_H1_R1_H2_R1

open Polynomial

namespace OMA.R_oeis_a344146_R1_H1_R1_H2_R1_H3_R1

/-- All proper divisor exponents through eight. Positive powers in this test are periodic
with period 2^j-1 modulo X^(2^j)-X, so the computation only needs small polynomials. -/
def H1 : Prop :=
  ∀ n j : ℕ, 4 ≤ n → n ≤ 5000 → 1 ≤ j → j ≤ 8 → j ∣ n → j < n →
    let row := OMA.R_oeis_a344146_R1_H1_R1.packedWitness.choose >>> (18*(n-4))
    let f := (X^n + X^(row%64) + X^((row>>>6)%64) + X^((row>>>12)%64) + 1 : (ZMod 2)[X])
    IsCoprime f (X^(2^j)-X)

/-- Long Frobenius checkpoints for odd proper prime divisors. -/
def H2 : Prop :=
  ∀ n q : ℕ, 4 ≤ n → n < 5000 → 2 < q → q < n → q.Prime → q ∣ n → 8 < n/q →
    let row := OMA.R_oeis_a344146_R1_H1_R1.packedWitness.choose >>> (18*(n-4))
    let f := (X^n + X^(row%64) + X^((row>>>6)%64) + X^((row>>>12)%64) + 1 : (ZMod 2)[X])
    IsCoprime f (X^(2^(n/q))-X)

theorem main : H1 → H2 → OMA.R_oeis_a344146_R1_H1_R1_H2_R1.H3 := by
  intro small large n q hn hi hq2 hqn hp hd
  by_cases h : n/q ≤ 8
  · have hn0 : 0 < n := by omega
    exact small n (n/q) hn (by omega) (Nat.div_pos (Nat.le_of_dvd hn0 hd) hp.pos)
      h (Nat.div_dvd_of_dvd hd) (Nat.div_lt_self hn0 hp.one_lt)
  · exact large n q hn hi hq2 hqn hp hd (by omega)

end OMA.R_oeis_a344146_R1_H1_R1_H2_R1_H3_R1
