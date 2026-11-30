import OMAReductions.R_oeis_a120121_R1

-- Fork-only compiler diagnostic. The checker is expected to reject the
-- final target guard because the long search ranges are still hypotheses.

namespace OMA.A120121Draft

def digitSumTotient (n : ℕ) : ℕ := n.totient

theorem digitSumTotient_correct (n : ℕ) : digitSumTotient n = n.totient := rfl

end OMA.A120121Draft



namespace OMA.A120121Draft

open OMA.S_oeis_a120121

private lemma list_sum_prod_bounds (digits : List ℕ) (h : ∀ d ∈ digits, d ≤ 9) :
    digits.sum ≤ 9 * digits.length ∧ digits.prod ≤ 9 ^ digits.length := by
  induction digits with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    obtain ⟨hs, hp⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hsum := Nat.add_le_add hd hs
    have hprod := Nat.mul_le_mul hd hp
    constructor
    · simpa [Nat.mul_succ, Nat.add_comm] using hsum
    · simpa [pow_succ, Nat.mul_comm] using hprod

private lemma decimal_growth_gap (k : ℕ) (hk : 85 ≤ k) :
    k * 9 ^ (k + 1) < 10 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hcoeff : (k + 1) * 9 ≤ 10 * k := by omega
    have hexp : k + 1 - 1 = (k - 1) + 1 := by omega
    calc
      (k + 1) * 9 ^ (k + 1 + 1) = ((k + 1) * 9) * 9 ^ (k + 1) := by
        rw [pow_succ (9 : ℕ) (k + 1)]
        ring
      _ ≤ (10 * k) * 9 ^ (k + 1) := Nat.mul_le_mul_right _ hcoeff
      _ = 10 * (k * 9 ^ (k + 1)) := Nat.mul_assoc _ _ _
      _ < 10 * 10 ^ (k - 1) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 10 ^ (k + 1 - 1) := by rw [hexp, pow_succ, mul_comm]

/-- No digit-totient fixed point can have 85 or more digits. -/
theorem digit_length_le {m : ℕ} (hm : IsDigitTotientFixedPoint m) :
    (Nat.digits 10 m).length ≤ 84 := by
  let digits := Nat.digits 10 m
  let k := digits.length
  change k ≤ 84
  by_contra! h
  have hk : 85 ≤ k := by omega
  have hl : 10 ^ (k - 1) ≤ m :=
    (Nat.lt_digits_length_iff (show 1 < 10 by decide) m).mp (show k - 1 < k by omega)
  obtain ⟨hs, hp⟩ := list_sum_prod_bounds digits fun d hd =>
    Nat.le_of_lt_succ (Nat.digits_lt_base (show 1 < 10 by decide) hd)
  have hfixed : m = Nat.totient (digits.prod * digits.sum) := hm
  have hm_le : m ≤ digits.prod * digits.sum := hfixed.le.trans (Nat.totient_le _)
  have hcalc : digits.prod * digits.sum ≤ k * 9 ^ (k + 1) := by
    calc
      _ ≤ 9 ^ k * (9 * k) := Nat.mul_le_mul hp hs
      _ = _ := by rw [pow_succ]; ring
  exact (not_lt_of_ge (hl.trans (hm_le.trans hcalc))) (decimal_growth_gap k hk)

end OMA.A120121Draft


namespace OMA.A120121Draft

private def digitPrimes : ℕ → List ℕ
  | 2 => [2]
  | 3 => [3]
  | 4 => [2, 2]
  | 5 => [5]
  | 6 => [2, 3]
  | 7 => [7]
  | 8 => [2, 2, 2]
  | 9 => [3, 3]
  | _ => []

private lemma digitPrimes_prod {d : ℕ} (h₁ : 1 ≤ d) (h₉ : d ≤ 9) :
    (digitPrimes d).prod = d := by
  interval_cases d <;> decide

private lemma digitPrimes_prime {d p : ℕ} (hd : d ≤ 9) (hp : p ∈ digitPrimes d) :
    p.Prime := by
  interval_cases d <;>
    simp only [digitPrimes, List.mem_cons, List.not_mem_nil, or_false, or_self] at hp
  all_goals
    first
    | subst p; decide
    | rcases hp with rfl | rfl <;> decide

private def primeStep (p : ℕ) (state : ℕ × ℕ) : ℕ × ℕ :=
  (p * state.1, (if p ∣ state.1 then p else p - 1) * state.2)

private lemma primeStep_correct {p : ℕ} (hp : p.Prime) (s : ℕ) :
    primeStep p (s, s.totient) = (p * s, (p * s).totient) := by
  by_cases hs : p ∣ s
  · simp [primeStep, hs, Nat.totient_mul_of_prime_of_dvd hs]
  · simp [primeStep, hs, Nat.totient_mul_of_prime_of_not_dvd hp hs]

private lemma fold_primes_correct (ps : List ℕ) (h : ∀ p ∈ ps, p.Prime) (s : ℕ) :
    ps.foldr primeStep (s, s.totient) = (ps.prod * s, (ps.prod * s).totient) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have hps (q : ℕ) (hq : q ∈ ps) := h q (List.mem_cons_of_mem _ hq)
    change primeStep p (ps.foldr primeStep (s, s.totient)) = _
    rw [ih hps, primeStep_correct hp]
    simp [Nat.mul_assoc]

def addDigitFactors (digit : ℕ) (state : ℕ × ℕ) : ℕ × ℕ :=
  (digitPrimes digit).foldr primeStep state

/-- The product of the argument and all digits, together with its totient. -/
def digitTotientState (digits : List ℕ) (s : ℕ) : ℕ × ℕ :=
  (digits.flatMap digitPrimes).foldr primeStep (s, digitSumTotient s)

theorem digitTotientState_cons (d : ℕ) (ds : List ℕ) (s : ℕ) :
    digitTotientState (d :: ds) s = addDigitFactors d (digitTotientState ds s) := by
  simp [digitTotientState, addDigitFactors, List.foldr_append]

/-- Compute the totient once for the small digit sum, then add the digit factors one at a time. -/
def fastDigitTotient (digits : List ℕ) (s : ℕ) : ℕ :=
  (digitTotientState digits s).2

private lemma flatMap_prod (digits : List ℕ) (h : ∀ d ∈ digits, 1 ≤ d ∧ d ≤ 9) :
    (digits.flatMap digitPrimes).prod = digits.prod := by
  induction digits with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨hd₁, hd₉⟩ := h d (by simp)
    simp only [List.flatMap_cons, List.prod_append, List.prod_cons]
    rw [digitPrimes_prod hd₁ hd₉, ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem digitTotientState_correct (digits : List ℕ) (s : ℕ)
    (h : ∀ d ∈ digits, 1 ≤ d ∧ d ≤ 9) :
    digitTotientState digits s = (digits.prod * s, (digits.prod * s).totient) := by
  have hprimes (p : ℕ) (hp : p ∈ digits.flatMap digitPrimes) : p.Prime := by
    obtain ⟨d, hd, hdp⟩ := List.mem_flatMap.mp hp
    exact digitPrimes_prime (h d hd).2 hdp
  simp [digitTotientState, digitSumTotient_correct,
    fold_primes_correct _ hprimes, flatMap_prod digits h]

theorem fastDigitTotient_correct (digits : List ℕ) (s : ℕ)
    (h : ∀ d ∈ digits, 1 ≤ d ∧ d ≤ 9) :
    fastDigitTotient digits s = (digits.prod * s).totient := by
  rw [fastDigitTotient, digitTotientState_correct digits s h]

/-- Combine a known product and its totient with the small digit sum. -/
def combinedTotient (state : ℕ × ℕ) (s : ℕ) : ℕ :=
  let g := state.1.gcd s
  (state.2 * digitSumTotient s * g) / digitSumTotient g

theorem combinedTotient_correct (p s : ℕ) :
    combinedTotient (p, p.totient) s = (p * s).totient := by
  by_cases hs : s = 0
  · simp [combinedTotient, hs, digitSumTotient_correct]
  · change (p.totient * digitSumTotient s * p.gcd s) / digitSumTotient (p.gcd s) = _
    rw [digitSumTotient_correct, digitSumTotient_correct, ← Nat.totient_gcd_mul_totient_mul]
    exact Nat.mul_div_cancel_left _ (Nat.totient_pos.mpr
      (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hs)))

/-- Multiplying the argument by b increases the totient by at most a factor of b. -/
theorem totient_mul_upper (a b : ℕ) : (a * b).totient ≤ b * a.totient := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb0 : b = 0
    · simp [hb0]
    by_cases hb1 : b = 1
    · simp [hb1]
    obtain ⟨p, hp, q, hb⟩ := Nat.exists_prime_and_dvd hb1
    have hq : 0 < q := by
      apply Nat.pos_of_ne_zero
      intro hq0
      exact hb0 (by simpa [hq0] using hb)
    have hqb : q < b := by
      rw [hb]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq
    have hprime : (p * (a * q)).totient ≤ p * (a * q).totient := by
      by_cases hpq : p ∣ a * q
      · rw [Nat.totient_mul_of_prime_of_dvd hpq]
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpq]
        exact Nat.mul_le_mul_right _ (Nat.sub_le p 1)
    calc
      (a * b).totient = (p * (a * q)).totient := by rw [hb]; ac_rfl
      _ ≤ p * (a * q).totient := hprime
      _ ≤ p * (q * a.totient) := Nat.mul_le_mul_left p (ih q hqb)
      _ = b * a.totient := by rw [hb, Nat.mul_assoc]

end OMA.A120121Draft


namespace OMA.A120121Draft

open OMA.S_oeis_a120121

private def upperBound (cap remaining : ℕ) (chosen : List ℕ) : ℕ :=
  fastDigitTotient chosen 1 * cap ^ remaining * (chosen.sum + cap * remaining)

private def checkLeaf (state : ℕ × ℕ) (total : ℕ) : Bool :=
  let m := combinedTotient state total
  decide (m ≤ 139968 ∨ m % 9 ≠ total % 9 ∨ (Nat.digits 10 m).prod ≠ state.1 ∨
    (Nat.digits 10 m).sum ≠ total)

private def checkTreeAux (lower : ℕ) : ℕ → ℕ → List ℕ → (ℕ × ℕ) → ℕ → Bool
  | 0, _, _, state, total => checkLeaf state total
  | remaining + 1, cap, chosen, state, total =>
    if state.2 * cap ^ (remaining + 1) * (total + cap * (remaining + 1)) < lower then true
    else (List.range cap).all fun i =>
      checkTreeAux lower remaining (i + 1) ((i + 1) :: chosen)
        (addDigitFactors (i + 1) state) (i + 1 + total)

/-- Search nonincreasing positive decimal digit lists, pruning only by an upper bound. -/
def checkTree (lower remaining cap : ℕ) (chosen : List ℕ) : Bool :=
  checkTreeAux lower remaining cap chosen (digitTotientState chosen 1) chosen.sum

private theorem checkTree_succ (lower remaining cap : ℕ) (chosen : List ℕ) :
    checkTree lower (remaining + 1) cap chosen =
      if upperBound cap (remaining + 1) chosen < lower then true
      else (List.range cap).all fun i => checkTree lower remaining (i + 1) ((i + 1) :: chosen) := by
  simp only [checkTree, checkTreeAux, upperBound, fastDigitTotient,
    digitTotientState_cons, List.sum_cons]

private lemma sum_prod_le (digits : List ℕ) {cap : ℕ} (h : ∀ d ∈ digits, d ≤ cap) :
    digits.sum ≤ cap * digits.length ∧ digits.prod ≤ cap ^ digits.length := by
  induction digits with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    obtain ⟨hs, hp⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    constructor
    · simpa [Nat.mul_succ, Nat.add_comm] using Nat.add_le_add hd hs
    · simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul hd hp

private theorem checkTree_sound (remaining chosen : List ℕ) (cap lower m : ℕ)
    (horder : remaining.Pairwise fun a b => b ≤ a)
    (hrem : ∀ d ∈ remaining, 1 ≤ d ∧ d ≤ cap)
    (hpre : ∀ d ∈ chosen, 1 ≤ d ∧ d ≤ 9) (hcap : cap ≤ 9) (hmin : lower ≤ m)
    (hm : IsDigitTotientFixedPoint m)
    (hprod : (Nat.digits 10 m).prod = chosen.prod * remaining.prod)
    (hsum : (Nat.digits 10 m).sum = chosen.sum + remaining.sum)
    (hcheck : checkTree lower remaining.length cap chosen = true) : m ≤ 139968 := by
  have hval : m = Nat.totient ((chosen.prod * remaining.prod) * (chosen.sum + remaining.sum)) := by
    change m = Nat.totient ((Nat.digits 10 m).prod * (Nat.digits 10 m).sum) at hm
    simpa only [hprod, hsum] using hm
  cases remaining with
  | nil =>
    have hpro : (Nat.digits 10 m).prod = chosen.prod := by simpa using hprod
    have hsu : (Nat.digits 10 m).sum = chosen.sum := by simpa using hsum
    have hstate : digitTotientState chosen 1 = (chosen.prod, chosen.prod.totient) := by
      simpa using digitTotientState_correct chosen 1 hpre
    have hfast : combinedTotient (chosen.prod, chosen.prod.totient) chosen.sum = m := by
      rw [combinedTotient_correct]
      simpa using hval.symm
    have hmod : m % 9 = chosen.sum % 9 := by
      have h := Nat.modEq_digits_sum 9 10 (by decide) m
      change m % 9 = (Nat.digits 10 m).sum % 9 at h
      simpa only [hsu] using h
    change checkLeaf (digitTotientState chosen 1) chosen.sum = true at hcheck
    rw [hstate] at hcheck
    unfold checkLeaf at hcheck
    have h := of_decide_eq_true hcheck
    simpa [hfast, hmod, hpro, hsu] using h
  | cons d ds =>
    have hd := hrem d (by simp)
    obtain ⟨hrem_sum, hrem_prod⟩ := sum_prod_le (d :: ds) (fun x hx => (hrem x hx).2)
    have hbound : m ≤ upperBound cap (ds.length + 1) chosen := by
      have hfast : fastDigitTotient chosen 1 = chosen.prod.totient := by
        simpa using fastDigitTotient_correct chosen 1 hpre
      calc
        m = Nat.totient (chosen.prod * ((d :: ds).prod * (chosen.sum + (d :: ds).sum))) := by
          rw [hval, Nat.mul_assoc]
        _ ≤ ((d :: ds).prod * (chosen.sum + (d :: ds).sum)) * chosen.prod.totient :=
          totient_mul_upper _ _
        _ = chosen.prod.totient * (d :: ds).prod * (chosen.sum + (d :: ds).sum) := by ring
        _ ≤ upperBound cap (ds.length + 1) chosen := by
          unfold upperBound
          rw [hfast]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hrem_prod)
            (Nat.add_le_add_left hrem_sum chosen.sum)
    have hnprune : ¬ upperBound cap (ds.length + 1) chosen < lower :=
      not_lt_of_ge (hmin.trans hbound)
    simp only [List.length_cons, checkTree_succ, if_neg hnprune, List.all_eq_true] at hcheck
    have hindex : d - 1 ∈ List.range cap := List.mem_range.mpr (by omega)
    have hchild := hcheck (d - 1) hindex
    rw [Nat.sub_add_cancel hd.1] at hchild
    have hsort := List.pairwise_cons.mp horder
    have hrem' (x : ℕ) (hx : x ∈ ds) : 1 ≤ x ∧ x ≤ d :=
      ⟨(hrem x (List.mem_cons_of_mem _ hx)).1, hsort.1 x hx⟩
    have hpre' (x : ℕ) (hx : x ∈ d :: chosen) : 1 ≤ x ∧ x ≤ 9 := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hd.1, hd.2.trans hcap⟩
      · exact hpre x hx
    have hprod' : (Nat.digits 10 m).prod = (d :: chosen).prod * ds.prod := by
      rw [hprod]
      simp only [List.prod_cons]
      ac_rfl
    have hsum' : (Nat.digits 10 m).sum = (d :: chosen).sum + ds.sum := by
      rw [hsum]
      simp only [List.sum_cons]
      ac_rfl
    exact checkTree_sound ds (d :: chosen) d lower m hsort.2 hrem' hpre'
      (hd.2.trans hcap) hmin hm hprod' hsum' hchild
termination_by remaining.length
decreasing_by simp_wf <;> omega

private lemma prod_eq_zero_of_mem_zero (digits : List ℕ) (h : 0 ∈ digits) : digits.prod = 0 := by
  induction digits with
  | nil => simp at h
  | cons d ds ih =>
    rcases List.mem_cons.mp h with hd | hds
    · subst d
      simp
    · simp [ih hds]

theorem fixed_point_le_of_checked
    (checked : ∀ k : ℕ, k ≤ 84 → checkTree (10 ^ (k - 1)) k 9 [] = true) :
    OMA.R_oeis_a120121_R1.H2 := by
  intro m hm
  change 0 < m ∧ IsDigitTotientFixedPoint m at hm
  let digits := Nat.digits 10 m
  let cmp := fun a b : ℕ => decide (b ≤ a)
  let descending := digits.mergeSort cmp
  have hperm : descending.Perm digits := List.mergeSort_perm digits cmp
  have htrans (a b c : ℕ) (hab : cmp a b = true) (hbc : cmp b c = true) :
      cmp a c = true := by
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab))
  have htotal (a b : ℕ) : (cmp a b || cmp b a) = true := by
    rcases Nat.le_total a b with h | h <;> simp [cmp, h]
  have hsorted : descending.Pairwise (fun a b => b ≤ a) := by
    simpa only [cmp, decide_eq_true_eq] using List.pairwise_mergeSort htrans htotal digits
  have hdigit (d : ℕ) (hd : d ∈ descending) : 1 ≤ d ∧ d ≤ 9 := by
    have hmem : d ∈ Nat.digits 10 m := hperm.mem_iff.mp hd
    refine ⟨?_, Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) hmem)⟩
    by_contra! h
    have hd0 : d = 0 := by omega
    have hzero := prod_eq_zero_of_mem_zero _ (hd0 ▸ hmem)
    have hfixed : m = Nat.totient ((Nat.digits 10 m).prod * (Nat.digits 10 m).sum) := hm.2
    simp [hzero] at hfixed
    omega
  have hlen : descending.length = (Nat.digits 10 m).length := hperm.length_eq
  have hmax : descending.length ≤ 84 := hlen.le.trans (digit_length_le hm.2)
  have hnz : descending.length ≠ 0 := by
    rw [hlen, List.length_eq_zero_iff]
    exact Nat.digits_ne_nil_iff_ne_zero.mpr hm.1.ne'
  have hmin : 10 ^ (descending.length - 1) ≤ m := by
    apply (Nat.lt_digits_length_iff (show 1 < 10 by decide) m).mp
    omega
  exact checkTree_sound descending [] 9 _ m hsorted hdigit (by simp) (by decide) hmin hm.2
    (by simpa using hperm.prod_eq.symm) (by simpa using hperm.sum_eq.symm)
    (checked _ hmax)

end OMA.A120121Draft


namespace OMA.A120121Draft

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem checkShortLengths (k : ℕ) (hk : k ≤ 6) :
    checkTree (10 ^ (k - 1)) k 9 [] = true := by
  interval_cases k <;> decide +kernel

end OMA.A120121Draft

open OMA.A120121Draft in
theorem OMA.solution :
    (∀ k : ℕ, 7 ≤ k → k ≤ 84 → checkTree (10 ^ (k - 1)) k 9 [] = true) →
    OMA.R_oeis_a120121_R1.H2 := by
  intro hlong
  apply fixed_point_le_of_checked
  intro k hk
  by_cases hsmall : k ≤ 6
  · exact checkShortLengths k hsmall
  · exact hlong k (by omega) hk
