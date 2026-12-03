import OMAReductions.R_oeis_a344146_R1_H1_R1_H2_R1

open Polynomial

namespace OMA.R_oeis_a344146_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n < 256 → 2 ∣ n →
    let row := OMA.R_oeis_a344146_R1_H1_R1.packedWitness.choose >>> (18 * (n - 4))
    let f := (X ^ n + X ^ (row % 64) + X ^ ((row >>> 6) % 64) +
      X ^ ((row >>> 12) % 64) + 1 : (ZMod 2)[X])
    IsCoprime f (X ^ (2 ^ (n / 2)) - X)

def H2 : Prop :=
  ∀ n : ℕ, 256 ≤ n → n < 3708 → 2 ∣ n →
    let row := OMA.R_oeis_a344146_R1_H1_R1.packedWitness.choose >>> (18 * (n - 4))
    let f := (X ^ n + X ^ (row % 64) + X ^ ((row >>> 6) % 64) +
      X ^ ((row >>> 12) % 64) + 1 : (ZMod 2)[X])
    IsCoprime f (X ^ (2 ^ (n / 2)) - X)

def H3 : Prop :=
  ∀ n : ℕ, 3708 ≤ n → n < 4730 → 2 ∣ n →
    let row := OMA.R_oeis_a344146_R1_H1_R1.packedWitness.choose >>> (18 * (n - 4))
    let f := (X ^ n + X ^ (row % 64) + X ^ ((row >>> 6) % 64) +
      X ^ ((row >>> 12) % 64) + 1 : (ZMod 2)[X])
    IsCoprime f (X ^ (2 ^ (n / 2)) - X)

def H4 : Prop :=
  ∀ n : ℕ, 4730 ≤ n → n < 5000 → 2 ∣ n →
    let row := OMA.R_oeis_a344146_R1_H1_R1.packedWitness.choose >>> (18 * (n - 4))
    let f := (X ^ n + X ^ (row % 64) + X ^ ((row >>> 6) % 64) +
      X ^ ((row >>> 12) % 64) + 1 : (ZMod 2)[X])
    IsCoprime f (X ^ (2 ^ (n / 2)) - X)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a344146_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hlo hhi heven
  by_cases hcut1 : n < 256
  · exact h1 n (by omega) hcut1 heven
  by_cases hcut2 : n < 3708
  · exact h2 n (by omega) hcut2 heven
  by_cases hcut3 : n < 4730
  · exact h3 n (by omega) hcut3 heven
  exact h4 n (by omega) (by omega) heven

end OMA.R_oeis_a344146_R1_H1_R1_H2_R1_H2_R1
