import OMAStatements.S_oeis_a045831

-- Credit: @JensFred

namespace OMA.A045831Draft

open OMA.S_oeis_a045831

private def residueKind (x : ℤ) : ℤ :=
  if x % 4 = 0 then 0 else if x % 4 = 2 then 2 else 1

private lemma pairAllowed_iff (x y : ℤ) : pairAllowed x y ↔ residueKind x ≠ residueKind y := by
  unfold pairAllowed residueKind
  rw [Int.add_emod, Int.sub_emod]
  have hx0 := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
  have hx4 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
  have hy0 := Int.emod_nonneg y (by decide : (4 : ℤ) ≠ 0)
  have hy4 := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 4)
  generalize x % 4 = a at *
  generalize y % 4 = b at *
  interval_cases a <;> interval_cases b <;> decide

private lemma residueKind_odd (x : ℤ) : residueKind x = 1 ↔ x % 2 = 1 := by
  unfold residueKind
  split <;> (try split) <;> omega

/-- If the first coordinate is odd, the other two coordinates are even. -/
private lemma other_even {x a b : ℤ} (hv : sodaliteVertex (x, a, b)) (hx : x % 2 = 1) :
    a % 2 = 0 ∧ b % 2 = 0 := by
  have hxk := (residueKind_odd x).mpr hx
  have hxa := (pairAllowed_iff x a).mp hv.1
  have hbx := (pairAllowed_iff b x).mp hv.2.2
  have hna : a % 2 ≠ 1 := fun h => hxa (hxk.trans ((residueKind_odd a).mpr h).symm)
  have hnb : b % 2 ≠ 1 := fun h => hbx (((residueKind_odd b).mpr h).trans hxk.symm)
  constructor <;> omega

private abbrev WeightedShell (k : ℕ) :=
  {p : ℤ × ℤ × ℤ // p.1 % 2 = 1 ∧ p.2.1 % 2 = 1 ∧ p.2.2 % 2 = 1 ∧
    p.1 ^ 2 + 2 * p.2.1 ^ 2 + 2 * p.2.2 ^ 2 = (k : ℤ)}

private abbrev FirstOddShell (k : ℕ) :=
  {p : ℤ × ℤ × ℤ // sodaliteVertex p ∧ p.1 % 2 = 1 ∧
    p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = (k : ℤ)}

/-- The weighted odd triples are precisely the shell vertices with an odd first coordinate. -/
def weightedShellEquiv (k : ℕ) : WeightedShell k ≃ FirstOddShell k where
  toFun p := ⟨(p.val.1, p.val.2.1 + p.val.2.2, p.val.2.1 - p.val.2.2), by
    rcases p with ⟨⟨x, y, z⟩, hx, hy, hz, hk⟩
    change x % 2 = 1 at hx
    change y % 2 = 1 at hy
    change z % 2 = 1 at hz
    refine ⟨?_, hx, ?_⟩
    · change pairAllowed x (y + z) ∧ pairAllowed (y + z) (y - z) ∧ pairAllowed (y - z) x
      simp only [pairAllowed]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · change x ^ 2 + (y + z) ^ 2 + (y - z) ^ 2 = (k : ℤ)
      nlinarith only [hk]⟩
  invFun p := ⟨(p.val.1, (p.val.2.1 + p.val.2.2) / 2, (p.val.2.1 - p.val.2.2) / 2), by
    rcases p with ⟨⟨x, a, b⟩, hv, hx, hk⟩
    obtain ⟨ha, hb⟩ := other_even hv hx
    have hp : pairAllowed a b := hv.2.1
    obtain ⟨hs, hd⟩ := hp
    have hy : ((a + b) / 2) % 2 = 1 := by omega
    have hz : ((a - b) / 2) % 2 = 1 := by omega
    have ha' : (a + b) / 2 + (a - b) / 2 = a := by omega
    have hb' : (a + b) / 2 - (a - b) / 2 = b := by omega
    refine ⟨hx, hy, hz, ?_⟩
    change x ^ 2 + 2 * ((a + b) / 2) ^ 2 + 2 * ((a - b) / 2) ^ 2 = (k : ℤ)
    change x ^ 2 + a ^ 2 + b ^ 2 = (k : ℤ) at hk
    have haSq := congrArg (fun t : ℤ => t ^ 2) ha'
    have hbSq := congrArg (fun t : ℤ => t ^ 2) hb'
    nlinarith only [hk, haSq, hbSq]⟩
  left_inv p := by
    rcases p with ⟨⟨x, y, z⟩, _⟩
    apply Subtype.ext
    change (x, (y + z + (y - z)) / 2, (y + z - (y - z)) / 2) = (x, y, z)
    congr <;> omega
  right_inv p := by
    rcases p with ⟨⟨x, a, b⟩, hv, hx, _⟩
    obtain ⟨ha, hb⟩ := other_even hv hx
    apply Subtype.ext
    change (x, (a + b) / 2 + (a - b) / 2, (a + b) / 2 - (a - b) / 2) = (x, a, b)
    congr <;> omega

private lemma residueKind_even {x : ℤ} (hx : x % 2 = 0) :
    residueKind x = 0 ∨ residueKind x = 2 := by
  unfold residueKind
  split <;> (try split) <;> omega

private lemma some_odd {x y z : ℤ} (h : sodaliteVertex (x, y, z)) :
    x % 2 = 1 ∨ y % 2 = 1 ∨ z % 2 = 1 := by
  by_contra! hn
  obtain ⟨hx, hy, hz⟩ := hn
  have hxy := (pairAllowed_iff x y).mp h.1
  have hyz := (pairAllowed_iff y z).mp h.2.1
  have hzx := (pairAllowed_iff z x).mp h.2.2
  rcases residueKind_even (show x % 2 = 0 by omega) with hx' | hx' <;>
    rcases residueKind_even (show y % 2 = 0 by omega) with hy' | hy' <;>
    rcases residueKind_even (show z % 2 = 0 by omega) with hz' | hz' <;> omega

private abbrev Shell (k : ℕ) :=
  {p : ℤ × ℤ × ℤ // sodaliteVertex p ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = (k : ℤ)}

private def rotatePoint (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (p.2.1, p.2.2, p.1)

private def rotateShell {k : ℕ} (p : Shell k) : Shell k :=
  ⟨rotatePoint p.val, ⟨p.property.1.2.1, p.property.1.2.2, p.property.1.1⟩, by
    have hk := p.property.2
    change p.val.2.1 ^ 2 + p.val.2.2 ^ 2 + p.val.1 ^ 2 = (k : ℤ)
    nlinarith only [hk]⟩

private def firstOdd {k : ℕ} (p : Shell k) (h : p.val.1 % 2 = 1) : FirstOddShell k :=
  ⟨p.val, p.property.1, h, p.property.2⟩

private def forgetFirst {k : ℕ} (p : FirstOddShell k) : Shell k :=
  ⟨p.val, p.property.1, p.property.2.2⟩

private def selectOrientation {k : ℕ} (p : Shell k) : Fin 3 × FirstOddShell k :=
  if hx : p.val.1 % 2 = 1 then (0, firstOdd p hx)
  else if hy : p.val.2.1 % 2 = 1 then (1, firstOdd (rotateShell p) hy)
  else
    have hz : p.val.2.2 % 2 = 1 := ((some_odd p.property.1).resolve_left hx).resolve_left hy
    (2, firstOdd (rotateShell (rotateShell p)) hz)

private def restoreOrientation {k : ℕ} (p : Fin 3 × FirstOddShell k) : Shell k :=
  if p.1 = 0 then forgetFirst p.2
  else if p.1 = 1 then rotateShell (rotateShell (forgetFirst p.2))
  else rotateShell (forgetFirst p.2)

/-- The three positions of the odd coordinate partition a geometric shell. -/
def shellOrientationEquiv (k : ℕ) : Shell k ≃ Fin 3 × FirstOddShell k where
  toFun := selectOrientation
  invFun := restoreOrientation
  left_inv p := by
    rcases p with ⟨⟨x, y, z⟩, hv, hk⟩
    by_cases hx : x % 2 = 1
    · simp [selectOrientation, restoreOrientation, firstOdd, forgetFirst, hx]
    · by_cases hy : y % 2 = 1
      · simp [selectOrientation, restoreOrientation, firstOdd, forgetFirst, rotateShell, rotatePoint, hx, hy]
      · simp [selectOrientation, restoreOrientation, firstOdd, forgetFirst, rotateShell, rotatePoint, hx, hy]
  right_inv p := by
    rcases p with ⟨i, ⟨⟨x, y, z⟩, hv, hx, hk⟩⟩
    obtain ⟨hy, hz⟩ := other_even hv hx
    change x % 2 = 1 at hx
    fin_cases i <;>
      simp [selectOrientation, restoreOrientation, firstOdd, forgetFirst, rotateShell, rotatePoint, hx, hy, hz]

end OMA.A045831Draft

namespace OMA.A045831Draft

open OMA.S_oeis_a045831

private abbrev OddInteger := {x : ℤ // x % 2 = 1}

private def signedOdd (negative : Bool) (n : ℕ) : ℤ :=
  if negative then -(2 * (n : ℤ) + 1) else 2 * (n : ℤ) + 1

private lemma signedOdd_mod (negative : Bool) (n : ℕ) : signedOdd negative n % 2 = 1 := by
  cases negative <;> simp [signedOdd]

private lemma signedOdd_natAbs (negative : Bool) (n : ℕ) :
    (signedOdd negative n).natAbs = 2 * n + 1 := by
  have hcast : 2 * (n : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ) := by push_cast <;> rfl
  have h := (congrArg Int.natAbs hcast).trans (Int.natAbs_natCast _)
  cases negative with
  | false => exact h
  | true => exact (Int.natAbs_neg _).trans h

private lemma signedOdd_is_negative (negative : Bool) (n : ℕ) :
    decide (signedOdd negative n < 0) = negative := by
  cases negative <;> simp [signedOdd] <;> omega

private lemma odd_natAbs_mod {x : ℤ} (hx : x % 2 = 1) : x.natAbs % 2 = 1 := by
  have hcast : (x.natAbs : ℤ) % 2 = 1 := by
    rcases Int.natAbs_eq x with h | h
    · exact (congrArg (fun z : ℤ => z % 2) h).symm.trans hx
    · have hmod := congrArg (fun z : ℤ => z % 2) h
      omega
  exact_mod_cast hcast

/-- An odd integer is determined by its sign and its positive odd index. -/
def oddIntegerEquiv : OddInteger ≃ Bool × ℕ where
  toFun x := (decide (x.val < 0), (x.val.natAbs - 1) / 2)
  invFun p := ⟨signedOdd p.1 p.2, signedOdd_mod p.1 p.2⟩
  left_inv x := by
    apply Subtype.ext
    change signedOdd (decide (x.val < 0)) ((x.val.natAbs - 1) / 2) = x.val
    have ha := odd_natAbs_mod x.property
    have hindex : 2 * (((x.val.natAbs - 1) / 2 : ℕ) : ℤ) + 1 = (x.val.natAbs : ℤ) := by
      have h : 2 * ((x.val.natAbs - 1) / 2) + 1 = x.val.natAbs := by omega
      exact_mod_cast h
    have hnonneg : (0 : ℤ) ≤ (x.val.natAbs : ℤ) := by positivity
    by_cases hn : x.val < 0
    · have hdec : decide (x.val < 0) = true := by simp [hn]
      rw [hdec]
      change -(2 * (((x.val.natAbs - 1) / 2 : ℕ) : ℤ) + 1) = x.val
      rcases Int.natAbs_eq x.val with h | h <;> omega
    · have hdec : decide (x.val < 0) = false := by simp [hn]
      rw [hdec]
      change 2 * (((x.val.natAbs - 1) / 2 : ℕ) : ℤ) + 1 = x.val
      rcases Int.natAbs_eq x.val with h | h <;> omega
  right_inv p := by
    rcases p with ⟨negative, n⟩
    change (decide (signedOdd negative n < 0),
      ((signedOdd negative n).natAbs - 1) / 2) = (negative, n)
    rw [signedOdd_is_negative, signedOdd_natAbs]
    congr 1
    omega

private lemma triangular_mul_two (n : ℕ) : triangular n * 2 = n * (n + 1) := by
  have h : 2 ∣ n * (n + 1) := by
    by_cases hn : n % 2 = 0
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hn) _
    · have hnext : (n + 1) % 2 = 0 := by omega
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hnext) _
  exact Nat.div_mul_cancel h

theorem odd_square_triangular (negative : Bool) (n : ℕ) :
    (signedOdd negative n) ^ 2 = 8 * (triangular n : ℤ) + 1 := by
  have ht : (triangular n : ℤ) * 2 = (n : ℤ) * ((n : ℤ) + 1) := by
    exact_mod_cast triangular_mul_two n
  cases negative <;> simp [signedOdd] <;> nlinarith only [ht]

end OMA.A045831Draft

namespace OMA.A045831Draft

open OMA.S_oeis_a045831

private abbrev Signs := Bool × Bool × Bool
private abbrev Indices := ℕ × ℕ × ℕ
private abbrev OddTuple := OddInteger × OddInteger × OddInteger

private def distributeSigns : Signs × Indices ≃ (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ) where
  toFun p := ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2))
  invFun p := ((p.1.1, p.2.1.1, p.2.2.1), (p.1.2, p.2.1.2, p.2.2.2))
  left_inv p := by rcases p with ⟨⟨a, b, c⟩, i, j, k⟩; rfl
  right_inv p := by rcases p with ⟨⟨a, i⟩, ⟨b, j⟩, c, k⟩; rfl

private def signsToOddTuple : Signs × Indices ≃ OddTuple :=
  distributeSigns.trans
    (Equiv.prodCongr oddIntegerEquiv.symm (Equiv.prodCongr oddIntegerEquiv.symm oddIntegerEquiv.symm))

private def triangularWeight (p : Indices) : ℕ :=
  triangular p.1 + 2 * triangular p.2.1 + 2 * triangular p.2.2

private abbrev TriangleShell (k : ℕ) := {p : Indices // 8 * triangularWeight p + 5 = k}

private def oddWeight (p : OddTuple) : ℤ := p.1.val ^ 2 + 2 * p.2.1.val ^ 2 + 2 * p.2.2.val ^ 2

private def separateSigns (k : ℕ) :
    Signs × TriangleShell k ≃ {p : Signs × Indices // 8 * triangularWeight p.2 + 5 = k} where
  toFun p := ⟨(p.1, p.2.val), p.2.property⟩
  invFun p := (p.val.1, ⟨p.val.2, p.property⟩)
  left_inv p := by rcases p with ⟨s, n, hn⟩; rfl
  right_inv p := by rcases p with ⟨⟨s, n⟩, hn⟩; rfl

private lemma signsToOddTuple_weight (p : Signs × Indices) :
    oddWeight (signsToOddTuple p) = ((8 * triangularWeight p.2 + 5 : ℕ) : ℤ) := by
  rcases p with ⟨⟨s, t, u⟩, i, j, k⟩
  change signedOdd s i ^ 2 + 2 * signedOdd t j ^ 2 + 2 * signedOdd u k ^ 2 =
    ((8 * triangularWeight (i, j, k) + 5 : ℕ) : ℤ)
  rw [odd_square_triangular, odd_square_triangular, odd_square_triangular]
  unfold triangularWeight
  push_cast <;> ring

private def forgetOddProofs (k : ℕ) :
    {p : OddTuple // oddWeight p = (k : ℤ)} ≃ WeightedShell k where
  toFun p := by
    rcases p with ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩, hk⟩
    exact ⟨(x, y, z), hx, hy, hz, hk⟩
  invFun p := by
    rcases p with ⟨⟨x, y, z⟩, hx, hy, hz, hk⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩), hk⟩
  left_inv p := by rcases p with ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩, hk⟩; rfl
  right_inv p := by rcases p with ⟨⟨x, y, z⟩, hx, hy, hz, hk⟩; rfl

private def signedTriangleEquiv (k : ℕ) : Signs × TriangleShell k ≃ WeightedShell k :=
  (separateSigns k).trans
    ((signsToOddTuple.subtypeEquiv (fun p => by rw [signsToOddTuple_weight]; omega)).trans
      (forgetOddProofs k))

private lemma raw_shell_count (k : ℕ) :
    thetaCoefficient k = 24 * Nat.card (TriangleShell k) := by
  calc
    thetaCoefficient k = Nat.card (Shell k) := rfl
    _ = Nat.card (Fin 3 × FirstOddShell k) := Nat.card_congr (shellOrientationEquiv k)
    _ = 3 * Nat.card (FirstOddShell k) := by
      simp [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3)]
    _ = 3 * Nat.card (WeightedShell k) := by rw [Nat.card_congr (weightedShellEquiv k)]
    _ = 3 * Nat.card (Signs × TriangleShell k) := by rw [Nat.card_congr (signedTriangleEquiv k)]
    _ = 24 * Nat.card (TriangleShell k) := by
      simp only [Signs, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] <;>
        ring

theorem all_coefficients (k : ℕ) : thetaCoefficient k =
    if k % 8 = 5 then 24 * a ((k - 5) / 8) else 0 := by
  rw [raw_shell_count]
  split_ifs with hk
  · have e : TriangleShell k ≃ {p : Indices // triangularWeight p = (k - 5) / 8} :=
      Equiv.subtypeEquivRight (fun p => by omega)
    change 24 * Nat.card (TriangleShell k) =
      24 * Nat.card {p : Indices // triangularWeight p = (k - 5) / 8}
    rw [Nat.card_congr e]
  · have hempty : IsEmpty (TriangleShell k) := ⟨fun p => hk (by
      have hp := p.property
      change 8 * triangularWeight p.val + 5 = k at hp
      omega)⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty), Nat.mul_zero]

end OMA.A045831Draft

theorem OMA.solution : type_of% @OMA.S_oeis_a045831.main :=
  OMA.A045831Draft.all_coefficients
