import OMAReductions.R_oeis_a120121_R1

-- Credit: @JensFred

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

open scoped BigOperators

/-- Precomputed totients for every possible digit sum up to 84 digits. -/
private def smallTotientTable : Array ℕ := #[
  0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12,
  6, 8, 8, 16, 6, 18, 8, 12, 10, 22, 8, 20, 12, 18,
  12, 28, 8, 30, 16, 20, 16, 24, 12, 36, 18, 24, 16, 40,
  12, 42, 20, 24, 22, 46, 16, 42, 20, 32, 24, 52, 18, 40,
  24, 36, 28, 58, 16, 60, 30, 36, 32, 48, 20, 66, 32, 44,
  24, 70, 24, 72, 36, 40, 36, 60, 24, 78, 32, 54, 40, 82,
  24, 64, 42, 56, 40, 88, 24, 72, 44, 60, 46, 72, 32, 96,
  42, 60, 40, 100, 32, 102, 48, 48, 52, 106, 36, 108, 40, 72,
  48, 112, 36, 88, 56, 72, 58, 96, 32, 110, 60, 80, 60, 100,
  36, 126, 64, 84, 48, 130, 40, 108, 66, 72, 64, 136, 44, 138,
  48, 92, 70, 120, 48, 112, 72, 84, 72, 148, 40, 150, 72, 96,
  60, 120, 48, 156, 78, 104, 64, 132, 54, 162, 80, 80, 82, 166,
  48, 156, 64, 108, 84, 172, 56, 120, 80, 116, 88, 178, 48, 180,
  72, 120, 88, 144, 60, 160, 92, 108, 72, 190, 64, 192, 96, 96,
  84, 196, 60, 198, 80, 132, 100, 168, 64, 160, 102, 132, 96, 180,
  48, 210, 104, 140, 106, 168, 72, 180, 108, 144, 80, 192, 72, 222,
  96, 120, 112, 226, 72, 228, 88, 120, 112, 232, 72, 184, 116, 156,
  96, 238, 64, 240, 110, 162, 120, 168, 80, 216, 120, 164, 100, 250,
  72, 220, 126, 128, 128, 256, 84, 216, 96, 168, 130, 262, 80, 208,
  108, 176, 132, 268, 72, 270, 128, 144, 136, 200, 88, 276, 138, 180,
  96, 280, 92, 282, 140, 144, 120, 240, 96, 272, 112, 192, 144, 292,
  84, 232, 144, 180, 148, 264, 80, 252, 150, 200, 144, 240, 96, 306,
  120, 204, 120, 310, 96, 312, 156, 144, 156, 316, 104, 280, 128, 212,
  132, 288, 108, 240, 162, 216, 160, 276, 80, 330, 164, 216, 166, 264,
  96, 336, 156, 224, 128, 300, 108, 294, 168, 176, 172, 346, 112, 348,
  120, 216, 160, 352, 116, 280, 176, 192, 178, 358, 96, 342, 180, 220,
  144, 288, 120, 366, 176, 240, 144, 312, 120, 372, 160, 200, 184, 336,
  108, 378, 144, 252, 190, 382, 128, 240, 192, 252, 192, 388, 96, 352,
  168, 260, 196, 312, 120, 396, 198, 216, 160, 400, 132, 360, 200, 216,
  168, 360, 128, 408, 160, 272, 204, 348, 132, 328, 192, 276, 180, 418,
  96, 420, 210, 276, 208, 320, 140, 360, 212, 240, 168, 430, 144, 432,
  180, 224, 216, 396, 144, 438, 160, 252, 192, 442, 144, 352, 222, 296,
  192, 448, 120, 400, 224, 300, 226, 288, 144, 456, 228, 288, 176, 460,
  120, 462, 224, 240, 232, 466, 144, 396, 184, 312, 232, 420, 156, 360,
  192, 312, 238, 478, 128, 432, 240, 264, 220, 384, 162, 486, 240, 324,
  168, 490, 160, 448, 216, 240, 240, 420, 164, 498, 200, 332, 250, 502,
  144, 400, 220, 312, 252, 508, 128, 432, 256, 324, 256, 408, 168, 460,
  216, 344, 192, 520, 168, 522, 260, 240, 262, 480, 160, 506, 208, 348,
  216, 480, 176, 424, 264, 356, 268, 420, 144, 540, 270, 360, 256, 432,
  144, 546, 272, 360, 200, 504, 176, 468, 276, 288, 276, 556, 180, 504,
  192, 320, 280, 562, 184, 448, 282, 324, 280, 568, 144, 570, 240, 380,
  240, 440, 192, 576, 272, 384, 224, 492, 192, 520, 288, 288, 292, 586,
  168, 540, 232, 392, 288, 592, 180, 384, 296, 396, 264, 598, 160, 600,
  252, 396, 300, 440, 200, 606, 288, 336, 240, 552, 192, 612, 306, 320,
  240, 616, 204, 618, 240, 396, 310, 528, 192, 500, 312, 360, 312, 576,
  144, 630, 312, 420, 316, 504, 208, 504, 280, 420, 256, 640, 212, 642,
  264, 336, 288, 646, 216, 580, 240, 360, 324, 652, 216, 520, 320, 432,
  276, 658, 160, 660, 330, 384, 328, 432, 216, 616, 332, 444, 264, 600,
  192, 672, 336, 360, 312, 676, 224, 576, 256, 452, 300, 682, 216, 544,
  294, 456, 336, 624, 176, 690, 344, 360, 346, 552, 224, 640, 348, 464,
  240, 700, 216, 648, 320, 368, 352, 600, 232, 708, 280, 468, 352, 660,
  192, 480, 356, 476, 358, 718, 192, 612, 342, 480, 360, 560, 220, 726,
  288, 486, 288, 672, 240, 732, 366, 336, 352, 660, 240, 738, 288, 432,
  312, 742, 240, 592, 372, 492, 320, 636, 200, 750, 368, 500, 336, 600,
  216
]

/-- Outside the finite table, fall back to the ordinary totient. -/
def digitSumTotient (n : ℕ) : ℕ :=
  if n < 757 then smallTotientTable[n]! else n.totient

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem table_matches_product :
    ∀ i : Fin 757, smallTotientTable[i.val]! =
      (i.val / ∏ p ∈ i.val.primeFactors, p) * ∏ p ∈ i.val.primeFactors, (p - 1) := by
  decide +kernel

theorem digitSumTotient_correct (n : ℕ) : digitSumTotient n = n.totient := by
  unfold digitSumTotient
  split_ifs with hn
  · exact (table_matches_product ⟨n, hn⟩).trans (Nat.totient_eq_div_primeFactors_mul n).symm
  · rfl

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
  · simp [primeStep, hs, Nat.totient_mul_of_prime_of_dvd hp hs]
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
      · rw [Nat.totient_mul_of_prime_of_dvd hp hpq]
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

private lemma fixedPoint_of_aggregates {m prod sum : ℕ}
    (hm : IsDigitTotientFixedPoint m)
    (hprod : (Nat.digits 10 m).prod = prod) (hsum : (Nat.digits 10 m).sum = sum) :
    m = Nat.totient (prod * sum) := by
  change m = Nat.totient ((Nat.digits 10 m).prod * (Nat.digits 10 m).sum) at hm
  simpa only [hprod, hsum] using hm

private theorem checkTree_sound (remaining : List ℕ) :
    ∀ (chosen : List ℕ) (cap lower m : ℕ),
      remaining.Pairwise (fun a b => b ≤ a) →
      (∀ d ∈ remaining, 1 ≤ d ∧ d ≤ cap) →
      (∀ d ∈ chosen, 1 ≤ d ∧ d ≤ 9) → cap ≤ 9 → lower ≤ m →
      IsDigitTotientFixedPoint m →
      (Nat.digits 10 m).prod = chosen.prod * remaining.prod →
      (Nat.digits 10 m).sum = chosen.sum + remaining.sum →
      checkTree lower remaining.length cap chosen = true → m ≤ 139968 := by
  induction remaining with
  | nil =>
    intro chosen cap lower m _ _ hpre _ _ hm hprod hsum hcheck
    have hval := fixedPoint_of_aggregates hm hprod hsum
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
  | cons d ds ih =>
    intro chosen cap lower m horder hrem hpre hcap hmin hm hprod hsum hcheck
    have hval := fixedPoint_of_aggregates hm hprod hsum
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
    exact ih (d :: chosen) d lower m hsort.2 hrem' hpre'
      (hd.2.trans hcap) hmin hm hprod' hsum' hchild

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
    intro hzero
    exact (Nat.digits_ne_nil_iff_ne_zero.mpr hm.1.ne')
      (List.eq_nil_of_length_eq_zero (hlen.symm.trans hzero))
  have hmin : 10 ^ (descending.length - 1) ≤ m := by
    apply (Nat.lt_digits_length_iff (show 1 < 10 by decide) m).mp
    omega
  exact checkTree_sound descending [] 9 _ m hsorted hdigit (by simp) (by decide) hmin hm.2
    (by simpa using hperm.prod_eq.symm) (by simpa using hperm.sum_eq.symm)
    (checked _ hmax)

end OMA.A120121Draft

namespace OMA.A120121Draft

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem checkLengths0_11 (k : ℕ) (hhi : k ≤ 11) :
    checkTree (10 ^ (k - 1)) k 9 [] = true := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem checkLengths12_14 (k : ℕ) (hlo : 12 ≤ k) (hhi : k ≤ 14) :
    checkTree (10 ^ (k - 1)) k 9 [] = true := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem checkLengths15_17 (k : ℕ) (hlo : 15 ≤ k) (hhi : k ≤ 17) :
    checkTree (10 ^ (k - 1)) k 9 [] = true := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem checkLengths18_20 (k : ℕ) (hlo : 18 ≤ k) (hhi : k ≤ 20) :
    checkTree (10 ^ (k - 1)) k 9 [] = true := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem checkLengths21_23 (k : ℕ) (hlo : 21 ≤ k) (hhi : k ≤ 23) :
    checkTree (10 ^ (k - 1)) k 9 [] = true := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem checkLengths24_27 (k : ℕ) (hlo : 24 ≤ k) (hhi : k ≤ 27) :
    checkTree (10 ^ (k - 1)) k 9 [] = true := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem checkLengths28_32 (k : ℕ) (hlo : 28 ≤ k) (hhi : k ≤ 32) :
    checkTree (10 ^ (k - 1)) k 9 [] = true := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem checkLengths33_43 (k : ℕ) (hlo : 33 ≤ k) (hhi : k ≤ 43) :
    checkTree (10 ^ (k - 1)) k 9 [] = true := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem checkLengths44_84 (k : ℕ) (hlo : 44 ≤ k) (hhi : k ≤ 84) :
    checkTree (10 ^ (k - 1)) k 9 [] = true := by
  interval_cases k <;> decide +kernel

theorem allLengthChecks (k : ℕ) (hk : k ≤ 84) :
    checkTree (10 ^ (k - 1)) k 9 [] = true := by
  by_cases h11 : k ≤ 11
  · exact checkLengths0_11 k h11
  by_cases h14 : k ≤ 14
  · exact checkLengths12_14 k (by omega) h14
  by_cases h17 : k ≤ 17
  · exact checkLengths15_17 k (by omega) h17
  by_cases h20 : k ≤ 20
  · exact checkLengths18_20 k (by omega) h20
  by_cases h23 : k ≤ 23
  · exact checkLengths21_23 k (by omega) h23
  by_cases h27 : k ≤ 27
  · exact checkLengths24_27 k (by omega) h27
  by_cases h32 : k ≤ 32
  · exact checkLengths28_32 k (by omega) h32
  by_cases h43 : k ≤ 43
  · exact checkLengths33_43 k (by omega) h43
  exact checkLengths44_84 k (by omega) hk

end OMA.A120121Draft

theorem OMA.solution : OMA.R_oeis_a120121_R1.H2 :=
  OMA.A120121Draft.fixed_point_le_of_checked OMA.A120121Draft.allLengthChecks
