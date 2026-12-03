import OMAReductions.R_oeis_a344146_R1_H1_R1_H2_R1_H3_R1

open Polynomial

namespace OMA.R_oeis_a344146_R1_H1_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ n q : ℕ, 4 ≤ n → n < 3202 → 2 < q → q < n → q.Prime → q ∣ n → 8 < n/q →
    let row := OMA.R_oeis_a344146_R1_H1_R1.packedWitness.choose >>> (18*(n-4))
    let f := (X^n + X^(row%64) + X^((row>>>6)%64) + X^((row>>>12)%64) + 1 : (ZMod 2)[X])
    IsCoprime f (X^(2^(n/q))-X)

def H2 : Prop :=
  ∀ n q : ℕ, 3202 ≤ n → n < 4012 → 2 < q → q < n → q.Prime → q ∣ n → 8 < n/q →
    let row := OMA.R_oeis_a344146_R1_H1_R1.packedWitness.choose >>> (18*(n-4))
    let f := (X^n + X^(row%64) + X^((row>>>6)%64) + X^((row>>>12)%64) + 1 : (ZMod 2)[X])
    IsCoprime f (X^(2^(n/q))-X)

def H3 : Prop :=
  ∀ n q : ℕ, 4012 ≤ n → n < 4561 → 2 < q → q < n → q.Prime → q ∣ n → 8 < n/q →
    let row := OMA.R_oeis_a344146_R1_H1_R1.packedWitness.choose >>> (18*(n-4))
    let f := (X^n + X^(row%64) + X^((row>>>6)%64) + X^((row>>>12)%64) + 1 : (ZMod 2)[X])
    IsCoprime f (X^(2^(n/q))-X)

def H4 : Prop :=
  ∀ n q : ℕ, 4561 ≤ n → n < 5000 → 2 < q → q < n → q.Prime → q ∣ n → 8 < n/q →
    let row := OMA.R_oeis_a344146_R1_H1_R1.packedWitness.choose >>> (18*(n-4))
    let f := (X^n + X^(row%64) + X^((row>>>6)%64) + X^((row>>>12)%64) + 1 : (ZMod 2)[X])
    IsCoprime f (X^(2^(n/q))-X)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a344146_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n q hlo hhi hodd hproper hprime hdiv hlong
  by_cases hcut1 : n < 3202
  · exact h1 n q (by omega) hcut1 hodd hproper hprime hdiv hlong
  by_cases hcut2 : n < 4012
  · exact h2 n q (by omega) hcut2 hodd hproper hprime hdiv hlong
  by_cases hcut3 : n < 4561
  · exact h3 n q (by omega) hcut3 hodd hproper hprime hdiv hlong
  exact h4 n q (by omega) hhi hodd hproper hprime hdiv hlong

end OMA.R_oeis_a344146_R1_H1_R1_H2_R1_H3_R1_H2_R1
