import OMAReductions.R_oeis_a340462_R1

namespace OMA.R_oeis_a340462_R1_H2_R1

private theorem square_residues :
    ∀ i : Fin 8, ((i.val : ℤ) ^ 2) % 16 = 1 → i.val = 1 ∨ i.val = 7 := by
  decide

theorem split_even_leg {m n : ℤ} (hn : 0 < n) (hm : n < m)
    (hs : IsSquare (16 * m * n + 1)) :
    (∃ w : ℤ, 0 < w ∧ m * n = w * (4 * w + 1)) ∨
      (∃ w : ℤ, 0 < w ∧ m * n = w * (4 * w - 1)) := by
  obtain ⟨z, hz⟩ := hs
  let y := |z|
  have hy : 0 ≤ y := abs_nonneg z
  have hsq : y ^ 2 = 16 * m * n + 1 := by
    dsimp [y]
    rw [sq_abs, pow_two]
    exact hz.symm
  have hmod : (y ^ 2) % 16 = 1 := by
    rw [hsq, show 16 * m * n = 16 * (m * n) by ring]
    omega
  let r := y % 8
  let q := y / 8
  have hform : y = 8 * q + r := by dsimp [q, r]; omega
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
  have hr8 : r < 8 := Int.emod_lt_of_pos _ (by decide)
  have hdiff : y ^ 2 = 16 * (4 * q ^ 2 + q * r) + r ^ 2 := by
    rw [hform]
    ring
  have hrmod : r ^ 2 % 16 = 1 := by
    rw [hdiff] at hmod
    omega
  let i : Fin 8 := ⟨r.toNat, by omega⟩
  have hi : (i.val : ℤ) = r := Int.toNat_of_nonneg hr0
  have hres := square_residues i (by rwa [hi])
  have hmn : 0 < m * n := mul_pos (by omega) hn
  rcases hres with hr | hr
  · have hry : r = 1 := by rw [← hi, hr]; rfl
    have hyy : y = 8 * q + 1 := by omega
    have hfac : m * n = q * (4 * q + 1) := by rw [hyy] at hsq; nlinarith
    have hq : 0 < q := by
      have hq0 : 0 ≤ q := by dsimp [q]; omega
      by_contra! h
      have he : q = 0 := by omega
      rw [he] at hfac
      simp at hfac
      omega
    exact Or.inl ⟨q, hq, hfac⟩
  · have hry : r = 7 := by rw [← hi, hr]; rfl
    let w := q + 1
    have hww : y = 8 * w - 1 := by dsimp [w]; omega
    refine Or.inr ⟨w, by dsimp [w, q]; omega, ?_⟩
    rw [hww] at hsq
    nlinarith

/-- A prime congruent to 7 modulo 8 cannot divide the parameter 16t + 1.
Modulo such a prime, the norm relation first forces both terms of a sum of squares to
vanish, then makes -2 a square. -/
private theorem prime_not_dvd_parameter {t : ℕ} {m n : ℤ}
    (hnorm : m^2 + n^2 = (24 * (t : ℤ) + 1) * (12 * (t : ℤ) + 1))
    (hsquare : IsSquare (8 * (m^2 - n^2) + 1))
    {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 7) : ¬ p ∣ 16*t + 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 3 := by omega
  obtain ⟨x, hx⟩ := hsquare
  have hsum : x^2 + (4*n)^2 = (3 * (16 * (t : ℤ) + 1))^2 := by
    linear_combination -hx + 8 * hnorm
  have hdif : (4*m)^2 = (3 * (16 * (t : ℤ) + 1))^2 + x^2 - 2 := by
    linear_combination hx + 8 * hnorm
  intro hdiv
  have hz := (ZMod.natCast_eq_zero_iff (16*t+1) p).2 hdiv
  push_cast at hz
  have hs := congrArg (fun a : ℤ => (a : ZMod p)) hsum
  have hd := congrArg (fun a : ℤ => (a : ZMod p)) hdif
  push_cast at hs hd
  rw [hz] at hs hd
  simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hs hd
  have hy : 4 * (n : ZMod p) = 0 := by
    by_contra hne
    have hquot : ((x : ZMod p) / (4 * (n : ZMod p)))^2 = -1 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hne)]
      linear_combination hs
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hquot hp4
  have hx0 : (x : ZMod p) = 0 := by
    apply sq_eq_zero_iff.mp
    simpa [hy] using hs
  have hsneg : IsSquare (-2 : ZMod p) := by
    refine ⟨4 * (m : ZMod p), ?_⟩
    simpa [hx0, pow_two] using hd.symm
  rcases (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsneg with h | h <;> omega

/-- The positive square root is congruent to 1 modulo 8. -/
def H1 : Prop := ∀ t : ℕ, ∀ m n w : ℤ, 0 < n → n < m → Int.gcd m n = 1 →
  m % 2 = 1 → 6 ∣ n →
  (∀ p : ℕ, p.Prime → p % 8 = 7 → ¬ p ∣ 16 * t + 1) →
  m ^ 2 + n ^ 2 = (24 * (t : ℤ) + 1) * (12 * t + 1) →
  0 < w → m * n = w * (4 * w + 1) → ¬ IsSquare (8 * (m ^ 2 - n ^ 2) + 1)

/-- The positive square root is congruent to 7 modulo 8. -/
def H2 : Prop := ∀ t : ℕ, ∀ m n w : ℤ, 0 < n → n < m → Int.gcd m n = 1 →
  m % 2 = 1 → 6 ∣ n →
  (∀ p : ℕ, p.Prime → p % 8 = 7 → ¬ p ∣ 16 * t + 1) →
  m ^ 2 + n ^ 2 = (24 * (t : ℤ) + 1) * (12 * t + 1) →
  0 < w → m * n = w * (4 * w - 1) → ¬ IsSquare (8 * (m ^ 2 - n ^ 2) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a340462_R1.H2 := by
  intro h₁ h₂ t m n hn hnm hcop hm hn6 hh ho he
  have ht : ∀ p : ℕ, p.Prime → p % 8 = 7 → ¬ p ∣ 16 * t + 1 :=
    fun p hp hp8 => prime_not_dvd_parameter hh ho hp hp8
  rcases split_even_leg hn hnm he with ⟨w, hw, hw'⟩ | ⟨w, hw, hw'⟩
  · exact h₁ t m n w hn hnm hcop hm hn6 ht hh hw hw' ho
  · exact h₂ t m n w hn hnm hcop hm hn6 ht hh hw hw' ho

end OMA.R_oeis_a340462_R1_H2_R1
