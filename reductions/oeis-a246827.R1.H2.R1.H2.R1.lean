import OMAReductions.R_oeis_a246827_R1_H2_R1

/-!
# A246827, local replacements for eight-Mersenne-prime multiples

When n = am and m is coprime to 30, replacing a by b doubles the
abundancy for (a,b) = (3,270), (45,27000), and (225,54000).
For an odd multiple of 3 with neither 9 nor 5 dividing it, the first
replacement always applies. The other two handle exact 3-adic exponent 2
and exact 5-adic exponent 1 or 2, respectively, for odd n.
-/

-- Credit: @Goldgom

namespace OMA.R_oeis_a246827_R1_H2_R1_H2_R1

open ArithmeticFunction

private theorem witness_of_seed (a b m : ℕ) (hn : 0 < a * m) (hb : 0 < b)
    (ha30 : a ∣ (30 : ℕ) ^ 4) (hb30 : b ∣ (30 : ℕ) ^ 4)
    (hc : Nat.Coprime m 30)
    (h : (sigma 1 b : ℚ) / b = 2 * ((sigma 1 a : ℚ) / a)) :
    ∃ x : ℕ, 0 < x ∧
      (sigma 1 x : ℚ) / x = 2 * (sigma 1 (a * m) : ℚ) / ((a * m : ℕ) : ℚ) := by
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    simp at hn
  have hc30 : Nat.Coprime (30 ^ 4) m := Nat.Coprime.pow_left 4 hc.symm
  have quot_mul (k : ℕ) (hk : Nat.Coprime k m) :
      (sigma 1 (k * m) : ℚ) / ((k * m : ℕ) : ℚ) =
        ((sigma 1 k : ℚ) / k) * ((sigma 1 m : ℚ) / m) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hk, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm]
  refine ⟨b * m, Nat.mul_pos hb hm, ?_⟩
  rw [mul_div_assoc, quot_mul b (hc30.of_dvd_left hb30), quot_mul a (hc30.of_dvd_left ha30),
    h, mul_assoc]

private theorem sigma270 : sigma 1 270 = 720 := by
  rw [show (270 : ℕ) = 10 * 27 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 10 27 by decide)]
  decide

private theorem sigma45 : sigma 1 45 = 78 := by decide

private theorem sigma225 : sigma 1 225 = 403 := by
  rw [show (225 : ℕ) = 9 * 25 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 9 25 by decide)]
  decide

private theorem sigma3375 : sigma 1 3375 = 6240 := by
  have h125 : sigma 1 125 = 156 := by
    rw [show (125 : ℕ) = 5 ^ 3 by decide,
      sigma_one_apply_prime_pow (show Nat.Prime 5 by decide)]
    decide
  rw [show (3375 : ℕ) = 27 * 125 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 27 125 by decide), h125]
  decide

private theorem sigma27000 : sigma 1 27000 = 93600 := by
  rw [show (27000 : ℕ) = 8 * 3375 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 8 3375 by decide), sigma3375]
  decide

private theorem sigma54000 : sigma 1 54000 = 193440 := by
  rw [show (54000 : ℕ) = 16 * 3375 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 16 3375 by decide), sigma3375]
  decide

/-- A246827 has a witness for every positive odd integer divisible by 3
and divisible by neither 9 nor 5. -/
private theorem witness_of_odd_of_three_dvd (n : ℕ) (hn : 0 < n) (ho : Odd n)
    (h3 : 3 ∣ n) (h9 : ¬ 9 ∣ n) (h5 : ¬ 5 ∣ n) :
    ∃ x : ℕ, 0 < x ∧ (sigma 1 x : ℚ) / x = 2 * (sigma 1 n : ℚ) / n := by
  obtain ⟨m, rfl⟩ := h3
  have hmo : Odd m := by
    obtain ⟨k, hk⟩ := ho
    refine ⟨m / 2, ?_⟩
    omega
  have hmc3 : Nat.Coprime 3 m := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).2
    rintro ⟨k, hk⟩
    exact h9 ⟨k, by omega⟩
  have hmc5 : Nat.Coprime 5 m := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).2
    rintro ⟨k, hk⟩
    exact h5 ⟨3 * k, by omega⟩
  have hmc30 : Nat.Coprime m 30 := by
    rw [Nat.coprime_comm, show (30 : ℕ) = (2 * 3) * 5 by decide]
    exact (hmo.coprime_two_left.mul hmc3).mul hmc5
  exact witness_of_seed 3 270 m hn (by decide) (by decide) (by decide) hmc30
    (by norm_num [sigma270, show sigma 1 3 = 4 by decide])

/-- The remaining single-factor-of-3 case, where 5 divides n. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → Odd n →
    (3 * 7 * 31 * 127 * 8191 * 131071 * 524287 * 2147483647) ∣ n →
    ¬ 9 ∣ n → 5 ∣ n →
    ∃ x : ℕ, 0 < x ∧ (ArithmeticFunction.sigma 1 x : ℚ) / x = 2 * (ArithmeticFunction.sigma 1 n : ℚ) / n

/-- The remaining case where 9 divides n, after the replacements for 45 and 225. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n →
    (3 * 7 * 31 * 127 * 8191 * 131071 * 524287 * 2147483647) ∣ n →
    9 ∣ n → ¬ (∃ m : ℕ, n = 45 * m ∧ Nat.Coprime m 30) →
    ¬ (∃ m : ℕ, n = 225 * m ∧ Nat.Coprime m 30) →
    ∃ x : ℕ, 0 < x ∧ (ArithmeticFunction.sigma 1 x : ℚ) / x = 2 * (ArithmeticFunction.sigma 1 n : ℚ) / n

theorem main : H1 → H2 → OMA.R_oeis_a246827_R1_H2_R1.H2 := by
  intro h1 h2 n hn ho h8
  by_cases h9 : 9 ∣ n
  · by_cases h45 : ∃ m : ℕ, n = 45 * m ∧ Nat.Coprime m 30
    · obtain ⟨m, rfl, hc⟩ := h45
      exact witness_of_seed 45 27000 m hn (by decide) (by decide) (by decide) hc
        (by norm_num [sigma27000, sigma45])
    by_cases h225 : ∃ m : ℕ, n = 225 * m ∧ Nat.Coprime m 30
    · obtain ⟨m, rfl, hc⟩ := h225
      exact witness_of_seed 225 54000 m hn (by decide) (by decide) (by decide) hc
        (by norm_num [sigma54000, sigma225])
    exact h2 n hn ho h8 h9 h45 h225
  by_cases h5 : 5 ∣ n
  · exact h1 n hn ho h8 h9 h5
  have h3 : 3 ∣ n := dvd_trans (by decide : (3 : ℕ) ∣
    3 * 7 * 31 * 127 * 8191 * 131071 * 524287 * 2147483647) h8
  exact witness_of_odd_of_three_dvd n hn ho h3 h9 h5

end OMA.R_oeis_a246827_R1_H2_R1_H2_R1
