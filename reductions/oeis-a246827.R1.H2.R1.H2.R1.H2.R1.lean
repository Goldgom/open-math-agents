import OMAReductions.R_oeis_a246827_R1_H2_R1_H2_R1

/-!
# A246827: divisor-sum replacements with every Mersenne prime present

The parent reduces the odd case to inputs divisible by every Mersenne prime.
In particular, 3 divides the input. Five coprime-factor replacements give
explicit witnesses in further cases, with and without a factor of 5.
-/

-- Credit: @Goldgom

namespace OMA.R_oeis_a246827_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction

private theorem witness_of_replacement (a b s e m : ℕ) (hn : 0 < a * m) (hb : 0 < b)
    (ha : a ∣ s ^ e) (hb' : b ∣ s ^ e) (hc : m.Coprime s)
    (h : (sigma 1 b : ℚ) / b = 2 * ((sigma 1 a : ℚ) / a)) :
    ∃ x : ℕ, 0 < x ∧
      (sigma 1 x : ℚ) / x = 2 * (sigma 1 (a * m) : ℚ) / ((a * m : ℕ) : ℚ) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm => by simp [hm] at hn
  have hs : Nat.Coprime (s ^ e) m := Nat.Coprime.pow_left e hc.symm
  have quot_mul (k : ℕ) (hk : k.Coprime m) :
      (sigma 1 (k * m) : ℚ) / ((k * m : ℕ) : ℚ) =
        ((sigma 1 k : ℚ) / k) * ((sigma 1 m : ℚ) / m) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hk, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm]
  refine ⟨b * m, Nat.mul_pos hb hm, ?_⟩
  rw [mul_div_assoc, quot_mul b (hs.of_dvd_left hb'), quot_mul a (hs.of_dvd_left ha),
    h, mul_assoc]

private theorem sigma270 : sigma 1 270 = 720 := by
  rw [show (270 : ℕ) = 10 * 27 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 10 27 by decide)]
  decide

private theorem sigma225 : sigma 1 225 = 403 := by
  rw [show (225 : ℕ) = 9 * 25 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 9 25 by decide)]
  decide

private theorem sigma125 : sigma 1 125 = 156 := by
  rw [show (125 : ℕ) = 5 ^ 3 by decide,
    sigma_one_apply_prime_pow (show Nat.Prime 5 by decide)]
  decide

private theorem sigma343 : sigma 1 343 = 400 := by
  rw [show (343 : ℕ) = 7 ^ 3 by decide,
    sigma_one_apply_prime_pow (show Nat.Prime 7 by decide)]
  decide

private theorem sigma3125 : sigma 1 3125 = 3906 := by
  rw [show (3125 : ℕ) = 5 ^ 5 by decide,
    sigma_one_apply_prime_pow (show Nat.Prime 5 by decide)]
  decide

private theorem sigma3375 : sigma 1 3375 = 6240 := by
  rw [show (3375 : ℕ) = 27 * 125 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 27 125 by decide), sigma125]
  decide

private theorem sigma27000 : sigma 1 27000 = 93600 := by
  rw [show (27000 : ℕ) = 8 * 3375 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 8 3375 by decide), sigma3375]
  decide

private theorem sigma54000 : sigma 1 54000 = 193440 := by
  rw [show (54000 : ℕ) = 16 * 3375 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 16 3375 by decide), sigma3375]
  decide

private theorem sigma2229500 : sigma 1 2229500 = 6115200 := by
  rw [show (2229500 : ℕ) = (4 * 125) * (343 * 13) by decide,
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (4 * 125) (343 * 13) by decide),
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 4 125 by decide),
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 343 13 by decide),
    sigma125, sigma343]
  decide

private theorem sigma525 : sigma 1 525 = 992 := by
  rw [show (525 : ℕ) = 21 * 25 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 21 25 by decide)]
  decide

private theorem sigma115762500 : sigma 1 115762500 = 437472000 := by
  rw [show (115762500 : ℕ) = (4 * 27) * (3125 * 343) by decide,
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (4 * 27) (3125 * 343) by decide),
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 4 27 by decide),
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 3125 343 by decide),
    sigma3125, sigma343]
  decide

private theorem witness_of_three (n : ℕ) (hn : 0 < n) (ho : Odd n)
    (h3 : 3 ∣ n) (h9 : ¬ 9 ∣ n) (h5 : ¬ 5 ∣ n) :
    ∃ x : ℕ, 0 < x ∧ (sigma 1 x : ℚ) / x = 2 * (sigma 1 n : ℚ) / n := by
  obtain ⟨m, rfl⟩ := h3
  have hmo : Odd m := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨m / 2, by omega⟩
  have hc3 : Nat.Coprime 3 m := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).2
    rintro ⟨k, hk⟩
    exact h9 ⟨k, by omega⟩
  have hc5 : Nat.Coprime 5 m := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).2
    rintro ⟨k, hk⟩
    exact h5 ⟨3 * k, by omega⟩
  have hc : m.Coprime 30 := by
    rw [Nat.coprime_comm, show (30 : ℕ) = (2 * 3) * 5 by decide]
    exact (hmo.coprime_two_left.mul_left hc3).mul_left hc5
  exact witness_of_replacement 3 270 30 4 m hn (by decide) (by decide) (by decide) hc
    (by norm_num [sigma270, show sigma 1 3 = 4 by decide])

/-- The case with no factor of 5 and at least two factors of 3. -/
def H1 : Prop := ∀ P : Finset ℕ,
  (∀ q, q ∈ P ↔ q.Prime ∧ ∃ k : ℕ, q = mersenne (k + 1)) →
  ∀ n : ℕ, 0 < n → Odd n → (∀ q ∈ P, q ∣ n) → ¬ 5 ∣ n → 9 ∣ n →
    ∃ x : ℕ, 0 < x ∧ (sigma 1 x : ℚ) / x = 2 * (sigma 1 n : ℚ) / n

/-- The case with a factor of 5, after excluding the four applicable replacements. -/
def H2 : Prop := ∀ P : Finset ℕ,
  (∀ q, q ∈ P ↔ q.Prime ∧ ∃ k : ℕ, q = mersenne (k + 1)) →
  ∀ n : ℕ, 0 < n → Odd n → (∀ q ∈ P, q ∣ n) → 5 ∣ n →
    ¬ (∃ m : ℕ, n = 45 * m ∧ m.Coprime 30) →
    ¬ (∃ m : ℕ, n = 225 * m ∧ m.Coprime 30) →
    ¬ (∃ m : ℕ, n = 35 * m ∧ m.Coprime 910) →
    ¬ (∃ m : ℕ, n = 525 * m ∧ m.Coprime 210) →
    ∃ x : ℕ, 0 < x ∧ (sigma 1 x : ℚ) / x = 2 * (sigma 1 n : ℚ) / n

theorem main : H1 → H2 → OMA.R_oeis_a246827_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 P hP n hn ho hall
  by_cases h5 : 5 ∣ n
  · by_cases h45 : ∃ m : ℕ, n = 45 * m ∧ m.Coprime 30
    · obtain ⟨m, rfl, hc⟩ := h45
      exact witness_of_replacement 45 27000 30 4 m hn (by decide) (by decide) (by decide) hc
        (by norm_num [sigma27000, show sigma 1 45 = 78 by decide])
    by_cases h225 : ∃ m : ℕ, n = 225 * m ∧ m.Coprime 30
    · obtain ⟨m, rfl, hc⟩ := h225
      exact witness_of_replacement 225 54000 30 4 m hn (by decide) (by decide) (by decide) hc
        (by norm_num [sigma54000, sigma225])
    by_cases h35 : ∃ m : ℕ, n = 35 * m ∧ m.Coprime 910
    · obtain ⟨m, rfl, hc⟩ := h35
      exact witness_of_replacement 35 2229500 910 3 m hn (by decide) (by decide) (by decide) hc
        (by norm_num [sigma2229500, show sigma 1 35 = 48 by decide])
    by_cases h525 : ∃ m : ℕ, n = 525 * m ∧ m.Coprime 210
    · obtain ⟨m, rfl, hc⟩ := h525
      exact witness_of_replacement 525 115762500 210 5 m hn (by decide) (by decide) (by decide) hc
        (by norm_num [sigma115762500, sigma525])
    exact h2 P hP n hn ho hall h5 h45 h225 h35 h525
  by_cases h9 : 9 ∣ n
  · exact h1 P hP n hn ho hall h5 h9
  have h3 : 3 ∣ n := hall 3 ((hP 3).mpr ⟨by decide, 1, by decide⟩)
  exact witness_of_three n hn ho h3 h9 h5

end OMA.R_oeis_a246827_R1_H2_R1_H2_R1_H2_R1
