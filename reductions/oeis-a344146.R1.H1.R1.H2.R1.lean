import OMAReductions.R_oeis_a344146_R1_H1_R1

open Polynomial
namespace A344146PrimeDegrees
open OMA.R_oeis_a344146_R1_H1_R1 (packedWitness)

private theorem coprime_linear_of_eval_one {f : (ZMod 2)[X]} {x : ZMod 2}
    (h : f.eval x = 1) : IsCoprime f (X - C x) := by
  obtain ⟨w, hw⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := x)
  rw [h, map_one] at hw
  refine ⟨1, -w, ?_⟩
  linear_combination hw

theorem prime_degree_checkpoints {n a b c : ℕ} (hn : n.Prime)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ q : ℕ, q.Prime → q ∣ n →
      IsCoprime (X^n + X^a + X^b + X^c + 1 : (ZMod 2)[X]) (X^(2^(n/q)) - X) := by
  intro q hq hdiv
  have heq : q = n := (hn.eq_one_or_self_of_dvd q hdiv).resolve_left hq.ne_one
  subst q
  rw [Nat.div_self hn.pos, pow_one]
  let f : (ZMod 2)[X] := X^n + X^a + X^b + X^c + 1
  change IsCoprime f (X^2 - X)
  have hzero : f.eval 0 = 1 := by simp [f, hn.ne_zero, ha.ne', hb.ne', hc.ne']
  have hone : f.eval 1 = 1 := by
    simp only [f, eval_add, eval_pow, eval_X, one_pow, eval_one]
    decide
  have cop := (coprime_linear_of_eval_one hzero).mul_right (coprime_linear_of_eval_one hone)
  simpa only [map_zero, sub_zero, map_one, mul_sub, ← sq, mul_one] using cop

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem allRowsPositive : (List.range 4997).all (fun i =>
  let row := packedWitness.choose >>> (18*i)
  decide (0 < row % 64 ∧ 0 < (row >>> 6) % 64 ∧ 0 < (row >>> 12) % 64)) = true := by
  rw [packedWitness.choose_spec]
  decide +kernel

theorem prime_rows_H2 : ∀ n : ℕ, 4 ≤ n → n ≤ 5000 → n.Prime →
    let row := packedWitness.choose >>> (18*(n-4))
    let f := (X^n + X^(row%64) + X^((row>>>6)%64) + X^((row>>>12)%64) + 1 : (ZMod 2)[X])
    ∀ q : ℕ, q.Prime → q ∣ n → IsCoprime f (X^(2^(n/q)) - X) := by
  intro n hlo hhi hn
  have hmem : n-4 ∈ List.range 4997 := List.mem_range.mpr (by omega)
  have hp := List.all_eq_true.mp allRowsPositive (n-4) hmem
  have h := of_decide_eq_true hp
  exact prime_degree_checkpoints hn h.1 h.2.1 h.2.2

end A344146PrimeDegrees

open Polynomial

namespace OMA.R_oeis_a344146_R1_H1_R1_H2_R1

/-- Both prime-divisor tests of the degree-5000 pentanomial. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ 5000 →
    let row := OMA.R_oeis_a344146_R1_H1_R1.packedWitness.choose >>> (18*(5000-4))
    let f := (X^5000 + X^(row % 64) + X^((row >>> 6) % 64) + X^((row >>> 12) % 64) + 1 : (ZMod 2)[X])
    IsCoprime f (X^(2^((5000 : ℕ)/q)) - X)

/-- At even degrees the last Frobenius checkpoint is n/2. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n < 5000 → 2 ∣ n →
    let row := OMA.R_oeis_a344146_R1_H1_R1.packedWitness.choose >>> (18*(n-4))
    let f := (X^n + X^(row % 64) + X^((row >>> 6) % 64) + X^((row >>> 12) % 64) + 1 : (ZMod 2)[X])
    IsCoprime f (X^(2^((n : ℕ)/2)) - X)

/-- For an odd proper prime divisor the checkpoint is at most n/3. -/
def H3 : Prop :=
  ∀ n q : ℕ, 4 ≤ n → n < 5000 → 2 < q → q < n → q.Prime → q ∣ n →
    let row := OMA.R_oeis_a344146_R1_H1_R1.packedWitness.choose >>> (18*(n-4))
    let f := (X^n + X^(row % 64) + X^((row >>> 6) % 64) + X^((row >>> 12) % 64) + 1 : (ZMod 2)[X])
    IsCoprime f (X^(2^((n : ℕ)/q)) - X)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a344146_R1_H1_R1.H2 := by
  intro top half odd
  dsimp only [OMA.R_oeis_a344146_R1_H1_R1.H2]
  intro n hlo hhi q hq hdiv
  by_cases htop : n = 5000
  · subst n
    exact top q hq hdiv
  have hlt : n < 5000 := by omega
  by_cases heq : q = n
  · subst q
    exact A344146PrimeDegrees.prime_rows_H2 n hlo hhi hq n hq hdiv
  by_cases heven : q = 2
  · subst q
    exact half n hlo hlt hdiv
  · have hqn := Nat.le_of_dvd (show 0 < n by omega) hdiv
    exact odd n q hlo hlt (by have h := hq.two_le; omega) (by omega) hq hdiv

end OMA.R_oeis_a344146_R1_H1_R1_H2_R1
