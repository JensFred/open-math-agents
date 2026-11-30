import OMAStatements.S_oeis_a090496
import Mathlib

-- Credit: @JensFred

namespace OMA.A090496Draft

open scoped BigOperators

abbrev IntegralAt (p : ℕ) [Fact p.Prime] (x : ℚ) : Prop :=
  Rat.padicValuation p x ≤ 1

lemma integral_mul {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : IntegralAt p x) (hy : IntegralAt p y) : IntegralAt p (x * y) :=
  ((Rat.padicValuation p).map_mul x y).trans_le (mul_le_one' hx hy)

private lemma integral_ratio_of_primes {p q : ℕ} [Fact p.Prime] (hq : q.Prime) :
    IntegralAt p ((p : ℚ) * (1 / q)) := by
  by_cases heq : q = p
  · subst q
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have h : (p : ℚ) * (1 / p) = 1 := by field_simp
    rw [h]
    simp
  · have hnp : ¬ p ∣ q := by
      intro h
      rcases (Nat.dvd_prime hq).mp h with h1 | hq'
      · exact (Fact.out : p.Prime).ne_one h1
      · exact heq hq'.symm
    have hden : ((1 : ℚ) / q).den ∣ q := by
      have h := Rat.den_dvd 1 (q : ℤ)
      rw [Rat.divInt_eq_div] at h
      exact Int.natCast_dvd_natCast.mp (by simpa using h)
    exact integral_mul (by exact_mod_cast Int.padicValuation_le_one p (p : ℤ))
      (Rat.padicValuation_le_one_iff.mpr fun h => hnp (h.trans hden))

/-- The local denominator bound needed by the Bernoulli power-sum argument. -/
theorem integral_prime_mul_bernoulli {p : ℕ} [Fact p.Prime] (n : ℕ) :
    IntegralAt p ((p : ℚ) * bernoulli n) := by
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, hk⟩ := hn
    have hn' : n = 2 * k := by omega
    rw [hn']
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    let primes := (Finset.range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)
    change (z : ℚ) = bernoulli (2 * k) + ∑ q ∈ primes, (1 : ℚ) / q at hz
    have hdecomp : (p : ℚ) * bernoulli (2 * k) =
        (p : ℚ) * z - ∑ q ∈ primes, (p : ℚ) * (1 / q) := by
      rw [hz, ← Finset.mul_sum]
      ring
    rw [hdecomp]
    apply (Rat.padicValuation p).map_sub_le
    · exact integral_mul (by exact_mod_cast Int.padicValuation_le_one p (p : ℤ))
        (Int.padicValuation_le_one p z)
    · apply (Rat.padicValuation p).map_sum_le
      intro q hq
      exact integral_ratio_of_primes (Finset.mem_filter.mp hq).2.1
  · by_cases h : n = 1
    · rw [h, bernoulli_one]
      have halg : (p : ℚ) * (-1 / 2) = -((p : ℚ) * (1 / 2)) := by ring
      rw [halg]
      change Rat.padicValuation p (-(↑p * (1 / 2))) ≤ 1
      rw [Valuation.map_neg]
      exact integral_ratio_of_primes Nat.prime_two
    · rw [bernoulli_eq_zero_of_odd hn (by
        have hpos := hn.pos
        omega), mul_zero]
      simp

end OMA.A090496Draft

namespace OMA.A090496Draft

open scoped BigOperators

lemma integral_one_div {p d : ℕ} [Fact p.Prime] (h : ¬ p ∣ d) :
    IntegralAt p ((1 : ℚ) / d) := by
  have hd : ((1 : ℚ) / d).den ∣ d := by
    have hn := Rat.den_dvd 1 (d : ℤ)
    rw [Rat.divInt_eq_div] at hn
    exact Int.natCast_dvd_natCast.mp (by simpa using hn)
  exact Rat.padicValuation_le_one_iff.mpr fun hp => h (hp.trans hd)

private def remainderTerm (p j i : ℕ) : ℚ :=
  ((p : ℚ) * bernoulli i) * ((j + 2).choose i : ℚ) *
    (p : ℚ) ^ (j - 1 - i) / (j + 2 : ℕ)

/-- A power sum is p times the Bernoulli number plus a p² multiple of a p-integral rational. -/
theorem power_sum_bernoulli_remainder (m p : ℕ) [Fact p.Prime]
    (hme : Even m) (hm : 4 ≤ m) (hden : ¬ p ∣ m + 1) :
    ∃ r : ℚ, IntegralAt p r ∧
      (∑ a ∈ Finset.range p, (a : ℚ) ^ m) =
        (p : ℚ) * bernoulli m + (p : ℚ) ^ 2 * r := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = j + 1 := ⟨m - 1, by omega⟩
  let r := ∑ i ∈ Finset.range j, remainderTerm p j i
  have hjOdd : Odd j := by
    obtain ⟨v, hv⟩ := hme
    exact ⟨j / 2, by omega⟩
  have hb : bernoulli j = 0 := bernoulli_eq_zero_of_odd hjOdd (by omega)
  refine ⟨r, ?_, ?_⟩
  · unfold r
    apply (Rat.padicValuation p).map_sum_le
    intro i _
    have hchoose : IntegralAt p ((j + 2).choose i : ℚ) := by
      exact_mod_cast Int.padicValuation_le_one p ((j + 2).choose i : ℤ)
    have hpower : IntegralAt p ((p : ℚ) ^ (j - 1 - i)) := by
      exact_mod_cast Int.padicValuation_le_one p ((p : ℤ) ^ (j - 1 - i))
    have hrecip := integral_one_div (p := p) (d := j + 2) hden
    unfold remainderTerm
    rw [div_eq_mul_inv, ← one_div]
    exact integral_mul (integral_mul (integral_mul (integral_prime_mul_bernoulli i) hchoose)
      hpower) hrecip
  · have hterms :
        (∑ i ∈ Finset.range j, bernoulli i * ((j + 2).choose i : ℚ) *
          (p : ℚ) ^ (j + 2 - i) / (j + 2 : ℕ)) = (p : ℚ) ^ 2 * r := by
      unfold r
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hexp : j + 2 - i = (j - 1 - i) + 3 := by
        have := Finset.mem_range.mp hi
        omega
      rw [hexp, pow_add]
      unfold remainderTerm
      ring
    rw [sum_range_pow p (j + 1), Finset.sum_range_succ, Finset.sum_range_succ]
    have hdenCast : ((j + 1 : ℕ) : ℚ) + 1 = ((j + 2 : ℕ) : ℚ) := by
      push_cast <;> ring
    rw [hdenCast, hterms, hb, Nat.choose_succ_self_right,
      show j + 1 + 1 - (j + 1) = 1 by omega, pow_one]
    have hd : ((j + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hd] <;> ring

end OMA.A090496Draft

namespace OMA.A090496Draft

open scoped BigOperators

private lemma nat_cast_zero_iff {p : ℕ} (n : ℕ) : (n : ZMod p) = 0 ↔ p ∣ n := by
  simpa only [Int.cast_natCast, Int.natCast_dvd_natCast] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) p)

private lemma numerator_dvd_of_residue {p d c : ℕ} [Fact p.Prime] {x z : ℚ}
    (hd : ¬ p ∣ d) (hz : IntegralAt p z)
    (h : (d : ℚ) * x = (c : ℚ) + (p : ℚ) * z) :
    p ∣ x.num.natAbs ↔ p ∣ c := by
  have hd0 : (d : ℚ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    intro hz
    exact hd (hz ▸ dvd_zero p)
  have hpx : IntegralAt p ((p : ℚ) * z) :=
    integral_mul (by exact_mod_cast Int.padicValuation_le_one p (p : ℤ)) hz
  have hcx : IntegralAt p ((c : ℚ) + (p : ℚ) * z) :=
    (Rat.padicValuation p).map_add_le
      (by exact_mod_cast Int.padicValuation_le_one p (c : ℤ)) hpx
  have hx_eq : x = ((c : ℚ) + (p : ℚ) * z) * (1 / (d : ℚ)) := by
    rw [← h]
    field_simp [hd0] <;> ring
  have hx : IntegralAt p x := by
    rw [hx_eq]
    exact integral_mul hcx (integral_one_div hd)
  have hzx : (z.den : ZMod p) ≠ 0 :=
    fun h0 => (Rat.padicValuation_le_one_iff.mp hz) ((nat_cast_zero_iff z.den).mp h0)
  have hxx : (x.den : ZMod p) ≠ 0 :=
    fun h0 => (Rat.padicValuation_le_one_iff.mp hx) ((nat_cast_zero_iff x.den).mp h0)
  have hdx : (d : ZMod p) ≠ 0 := fun h0 => hd ((nat_cast_zero_iff d).mp h0)
  have hcleared : (d : ℤ) * x.num * z.den =
      (c : ℤ) * x.den * z.den + (p : ℤ) * z.num * x.den := by
    exact_mod_cast (show (d : ℚ) * (x.num : ℚ) * (z.den : ℚ) =
        (c : ℚ) * (x.den : ℚ) * (z.den : ℚ) + (p : ℚ) * (z.num : ℚ) * (x.den : ℚ) by
      calc
        _ = ((d : ℚ) * x) * ((x.den : ℚ) * (z.den : ℚ)) := by
          rw [← Rat.mul_den_eq_num]
          ring
        _ = ((c : ℚ) + (p : ℚ) * z) * ((x.den : ℚ) * (z.den : ℚ)) := by rw [h]
        _ = (c : ℚ) * (x.den : ℚ) * (z.den : ℚ) + (p : ℚ) * (z * (z.den : ℚ)) * (x.den : ℚ) := by
          ring
        _ = _ := by rw [Rat.mul_den_eq_num])
  have hmod : (d : ZMod p) * (x.num : ZMod p) * (z.den : ZMod p) =
      (c : ZMod p) * (x.den : ZMod p) * (z.den : ZMod p) := by
    have hcast := congrArg (Int.castRingHom (ZMod p)) hcleared
    push_cast at hcast
    simpa using hcast
  have hflat := mul_right_cancel₀ hzx hmod
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← nat_cast_zero_iff]
  have hzero :
      (d : ZMod p) * (x.num : ZMod p) = 0 ↔ (c : ZMod p) * (x.den : ZMod p) = 0 := by rw [hflat]
  simpa [mul_eq_zero, hdx, hxx] using hzero

theorem bernoulli_num_dvd_iff_of_power_sum_residue
    (m p s : ℕ) [Fact p.Prime]
    (hme : Even m) (hm : 4 ≤ m) (hm0 : ¬ p ∣ m) (hm1 : ¬ p ∣ m + 1)
    (hres : (∑ a ∈ Finset.range p, a ^ m) % (p ^ 2) = p * s) :
    p ∣ ((bernoulli m / (m : ℚ)).num.natAbs) ↔ p ∣ s := by
  obtain ⟨r, hr, hr_eq⟩ := power_sum_bernoulli_remainder m p hme hm hm1
  let q := (∑ a ∈ Finset.range p, a ^ m) / (p ^ 2)
  have hsum : (∑ a ∈ Finset.range p, (a : ℚ) ^ m) =
      (p : ℚ) * s + (p : ℚ) ^ 2 * q := by
    have h := Nat.mod_add_div (∑ a ∈ Finset.range p, a ^ m) (p ^ 2)
    rw [hres] at h
    exact_mod_cast h.symm
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hmQ : (m : ℚ) ≠ 0 := by positivity
  have hBernoulli : bernoulli m = (s : ℚ) + (p : ℚ) * ((q : ℚ) - r) := by
    apply mul_left_cancel₀ hp0
    linarith only [hr_eq, hsum]
  have hq : IntegralAt p (q : ℚ) := by exact_mod_cast Int.padicValuation_le_one p (q : ℤ)
  apply numerator_dvd_of_residue hm0 ((Rat.padicValuation p).map_sub_le hq hr)
  have hcancel : (m : ℚ) * (bernoulli m / (m : ℚ)) = bernoulli m := by
    field_simp [hmQ] <;> ring
  exact hcancel.trans hBernoulli

end OMA.A090496Draft

namespace OMA.A090496Draft

open scoped BigOperators

private def fastPowMod (a b n : ℕ) : ℕ :=
  if hn : n = 0 then 1 % b
  else
    let x := fastPowMod a b (n / 2)
    let square := (x * x) % b
    if n % 2 = 0 then square else (square * (a % b)) % b
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)

private theorem fastPowMod_correct (a b n : ℕ) : fastPowMod a b n = a ^ n % b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [fastPowMod]
      simp
    · have hhalf : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      simp only [fastPowMod, dif_neg hn, ih (n / 2) hhalf]
      let h := n / 2
      have hp : (a ^ h % b * (a ^ h % b)) % b = (a ^ h * a ^ h) % b :=
        (Nat.mul_mod (a ^ h) (a ^ h) b).symm
      change (if n % 2 = 0 then (a ^ h % b * (a ^ h % b)) % b
        else ((a ^ h % b * (a ^ h % b)) % b * (a % b)) % b) = a ^ n % b
      rw [hp]
      by_cases heven : n % 2 = 0
      · rw [if_pos heven]
        have he : h + h = n := by dsimp [h]; omega
        rw [← pow_add, he]
      · rw [if_neg heven, ← Nat.mul_mod, ← pow_add, ← pow_succ]
        have ho : h + h + 1 = n := by dsimp [h]; omega
        rw [ho]

private lemma sum_mod_congr (s : Finset ℕ) (f g : ℕ → ℕ) (m : ℕ)
    (h : ∀ a, f a % m = g a % m) :
    (∑ a ∈ s, f a) % m = (∑ a ∈ s, g a) % m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    calc
      _ = (f a % m + (∑ j ∈ s, f j) % m) % m := Nat.add_mod _ _ _
      _ = (g a % m + (∑ j ∈ s, g j) % m) % m := by rw [h, ih]
      _ = _ := (Nat.add_mod _ _ _).symm

theorem power_sum_fast_remainder (m p : ℕ) :
    (∑ a ∈ Finset.range p, a ^ m) % (p ^ 2) =
      (∑ a ∈ Finset.range p, fastPowMod a (p ^ 2) m) % (p ^ 2) := by
  apply sum_mod_congr
  intro a
  rw [fastPowMod_correct, Nat.mod_mod]

end OMA.A090496Draft

namespace OMA.A090496Draft

private lemma gcd_of_prime_pair {p r numerator : ℕ} (hr : r.Prime)
    (hp : p ∣ numerator) (hnr : ¬ r ∣ numerator) :
    Nat.gcd numerator (p * r) = p := by
  have hcop : Nat.Coprime r numerator := hr.coprime_iff_not_dvd.mpr hnr
  have hgcd : Nat.Coprime r (Nat.gcd numerator (p * r)) :=
    hcop.coprime_dvd_right (Nat.gcd_dvd_left _ _)
  apply Nat.dvd_antisymm
  · exact hgcd.symm.dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd hp (dvd_mul_right p r)

/-- Once the four Bernoulli divisibility checks are formalized, arithmetic
alone excludes the proposed progression even in its weaker containment form. -/
theorem progression_counterexample (num : ℕ → ℕ)
    (h157a : 157 ∣ num 4789) (h61 : ¬ 61 ∣ num 4789)
    (h157b : 157 ∣ num 8557) (h109 : ¬ 109 ∣ num 8557) :
    ¬ ∃ start : ℕ, ∀ n : ℕ, Nat.gcd (num n) (2 * n - 1) = 157 →
      ∃ k : ℕ, n = start + 157 * ((157 - 1) / 2) * k := by
  intro h
  obtain ⟨start, h⟩ := h
  have ha : Nat.gcd (num 4789) (2 * 4789 - 1) = 157 :=
    gcd_of_prime_pair (by decide : Nat.Prime 61) h157a h61
  have hb : Nat.gcd (num 8557) (2 * 8557 - 1) = 157 :=
    gcd_of_prime_pair (by decide : Nat.Prime 109) h157b h109
  obtain ⟨i, hi⟩ := h 4789 ha
  obtain ⟨j, hj⟩ := h 8557 hb
  norm_num at hi hj
  omega

end OMA.A090496Draft

namespace OMA.A090496Draft

open scoped BigOperators

def numerator (n : ℕ) : ℕ :=
  (bernoulli (2 * n) / (2 * n : ℕ)).num.natAbs

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem numerator_checks :
    157 ∣ numerator 4789 ∧ ¬ 61 ∣ numerator 4789 ∧
      157 ∣ numerator 8557 ∧ ¬ 109 ∣ numerator 8557 := by
  letI : Fact (Nat.Prime 157) := ⟨by decide⟩
  letI : Fact (Nat.Prime 61) := ⟨by decide⟩
  letI : Fact (Nat.Prime 109) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 157 ∣ ((bernoulli 9578 / (9578 : ℕ)).num.natAbs)
    exact (bernoulli_num_dvd_iff_of_power_sum_residue 9578 157 0
      (by decide) (by decide) (by decide) (by decide)
      (by rw [power_sum_fast_remainder]; decide +kernel)).mpr (dvd_zero _)
  · change ¬ 61 ∣ ((bernoulli 9578 / (9578 : ℕ)).num.natAbs)
    exact (bernoulli_num_dvd_iff_of_power_sum_residue 9578 61 24
      (by decide) (by decide) (by decide) (by decide)
      (by rw [power_sum_fast_remainder]; decide +kernel)).not.mpr (by decide)
  · change 157 ∣ ((bernoulli 17114 / (17114 : ℕ)).num.natAbs)
    exact (bernoulli_num_dvd_iff_of_power_sum_residue 17114 157 0
      (by decide) (by decide) (by decide) (by decide)
      (by rw [power_sum_fast_remainder]; decide +kernel)).mpr (dvd_zero _)
  · change ¬ 109 ∣ ((bernoulli 17114 / (17114 : ℕ)).num.natAbs)
    exact (bernoulli_num_dvd_iff_of_power_sum_residue 17114 109 62
      (by decide) (by decide) (by decide) (by decide)
      (by rw [power_sum_fast_remainder]; decide +kernel)).not.mpr (by decide)

theorem no_progression_for_157 :
    ¬ ∃ start : ℕ, ∀ n : ℕ, Nat.gcd (numerator n) (2 * n - 1) = 157 →
      ∃ k : ℕ, n = start + 157 * ((157 - 1) / 2) * k := by
  obtain ⟨ha, hb, hc, hd⟩ := numerator_checks
  exact progression_counterexample numerator ha hb hc hd

end OMA.A090496Draft

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a090496.main) := by
  intro h
  apply OMA.A090496Draft.no_progression_for_157
  simpa only [OMA.S_oeis_a090496.q, OMA.S_oeis_a090496.N1,
    OMA.A090496Draft.numerator, Nat.cast_mul, Nat.cast_ofNat] using h 157 (by decide)
