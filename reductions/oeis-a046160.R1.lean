import OMAStatements.S_oeis_a046160
import Mathlib

namespace OMA.R_oeis_a046160_R1

open OMA.S_oeis_a046160

private theorem reflect_residue (c : Column) (j : Fin 5)
    (hc : (c 0 + c 1 + c 2 + c 3 + c 4) % 3 = 0) (i : Fin 5) :
    reflect c j i % 3 = c i % 3 := by
  by_cases h : i = j
  · subst i
    unfold reflect
    rw [Function.update_self]
    omega
  · simp [reflect, Function.update_of_ne h]

private theorem column_residue (c : Column) (w : List (Fin 5))
    (hc : (c 0 + c 1 + c 2 + c 3 + c 4) % 3 = 0) :
    ∀ i : Fin 5, columnAfter c w i % 3 = c i % 3 := by
  induction w with
  | nil => intro i; rfl
  | cons j w ih =>
    have h0 := ih 0
    have h1 := ih 1
    have h2 := ih 2
    have h3 := ih 3
    have h4 := ih 4
    let d := columnAfter c w
    have hd : (d 0 + d 1 + d 2 + d 3 + d 4) % 3 = 0 := by
      dsimp [d]
      omega
    intro i
    exact (reflect_residue d j hd i).trans (ih i)

private theorem bend_residue {b : ℤ} (h : occursOffPlane b) :
    b % 3 = 0 ∨ b % 3 = 2 := by
  obtain ⟨w, i, rfl, _⟩ := h
  rw [column_residue bends w (by decide) i]
  fin_cases i <;> decide

private theorem after_append (c : Column) (u v : List (Fin 5)) :
    columnAfter c (u ++ v) = columnAfter (columnAfter c v) u := by
  induction u with
  | nil => rfl
  | cons j u ih => simp only [List.cons_append, columnAfter, ih]

private theorem reflect_coordinate (c : Column) (i : Fin 5) :
    reflect c i i = c 0 + c 1 + c 2 + c 3 + c 4 - 2 * c i := by
  unfold reflect
  exact Function.update_self _ _ _

private theorem reflect_other (c : Column) {i j : Fin 5} (h : j ≠ i) :
    reflect c i j = c j := by
  simp only [reflect, Function.update_of_ne h]

set_option maxHeartbeats 1000000 in
private theorem six_moves (c : Column) :
    let d := columnAfter c ([4, 3, 1, 4, 3, 1] : List (Fin 5))
    d 0 = c 0 ∧ d 1 = 6 * c 0 - 2 * c 1 + 6 * c 2 + 3 * c 4 ∧ d 2 = c 2 ∧
      d 3 = 9 * c 0 - 3 * c 1 + 9 * c 2 + c 3 + 3 * c 4 ∧
      d 4 = 12 * c 0 - 3 * c 1 + 12 * c 2 + 4 * c 4 := by
  dsimp only
  simp (disch := decide) only [columnAfter, reflect_coordinate, reflect_other]
  repeat' constructor
  all_goals ring

private theorem closed_forms (t : ℕ) :
    let w := (List.replicate t ([4, 3, 1, 4, 3, 1] : List (Fin 5))).flatten
    let c := columnAfter bends w
    let h := columnAfter weightedHeights w
    c 0 = -1 ∧ c 1 = 2 + 9 * (t : ℤ) ^ 2 ∧ c 2 = 2 ∧
      c 3 = 3 + 3 * (t : ℤ) + 9 * (t : ℤ) ^ 2 ∧
      c 4 = 3 + 6 * (t : ℤ) + 9 * (t : ℤ) ^ 2 ∧
      h 0 = 0 ∧ h 1 = 1 - 9 * (t : ℤ) ^ 2 ∧ h 2 = -1 ∧
      h 3 = -(3 * (t : ℤ) + 9 * (t : ℤ) ^ 2) ∧
      h 4 = -(6 * (t : ℤ) + 9 * (t : ℤ) ^ 2) := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨b0, b1, b2, b3, b4, h0, h1, h2, h3, h4⟩
    rcases six_moves (columnAfter bends
      (List.replicate t ([4, 3, 1, 4, 3, 1] : List (Fin 5))).flatten) with
      ⟨cb0, cb1, cb2, cb3, cb4⟩
    rcases six_moves (columnAfter weightedHeights
      (List.replicate t ([4, 3, 1, 4, 3, 1] : List (Fin 5))).flatten) with
      ⟨ch0, ch1, ch2, ch3, ch4⟩
    simp only [List.replicate_succ, List.flatten_cons, after_append, Nat.cast_succ,
      cb0, cb1, cb2, cb3, cb4, ch0, ch1, ch2, ch3, ch4, b0, b1, b2, b3, b4, h0, h1, h2, h3, h4]
    repeat' constructor
    all_goals ring

private theorem family_two (t : ℕ) : occursOffPlane (2 + 9 * (t : ℤ) ^ 2) := by
  rcases closed_forms t with ⟨_, hb, _, _, _, _, hh, _, _, _⟩
  refine ⟨(List.replicate t ([4, 3, 1, 4, 3, 1] : List (Fin 5))).flatten, 1, hb, ?_⟩
  intro hz
  rw [hz] at hh
  omega

private theorem family_zero (t : ℕ) (ht : 0 < t) :
    occursOffPlane (3 + 3 * (t : ℤ) + 9 * (t : ℤ) ^ 2) := by
  rcases closed_forms t with ⟨_, _, _, hb, _, _, _, _, hh, _⟩
  refine ⟨(List.replicate t ([4, 3, 1, 4, 3, 1] : List (Fin 5))).flatten, 3, hb, ?_⟩
  intro hz
  rw [hz] at hh
  have hpos : (0 : ℤ) < t := by exact_mod_cast ht
  nlinarith [sq_nonneg (t : ℤ)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem small_bends (b : ℤ) (hpos : 0 < b) (hle : b ≤ 300)
    (hthree : b ≠ 3) (hres : b % 3 = 0 ∨ b % 3 = 2) : occursOffPlane b := by
  let entries : Array (List (Fin 5) × Fin 5) := #[
    ([], 0), ([], 1), ([], 0), ([], 0), ([1], 1),
    ([3, 1], 3), ([], 0), ([2, 1], 2), ([4, 3, 1], 4), ([], 0),
    ([2, 3, 1], 2), ([3, 2, 1], 3), ([], 0), ([0, 1], 0), ([3, 1, 4, 3, 1], 3),
    ([], 0), ([1, 0], 1), ([4, 2, 3, 1], 4), ([], 0), ([0, 2, 1], 0),
    ([3, 0, 1], 3), ([], 0), ([2, 0, 1], 2), ([4, 2, 3, 2, 1], 4), ([], 0),
    ([0, 2, 3, 1], 0), ([4, 0, 3, 1], 4), ([], 0), ([1, 3, 0], 1), ([3, 1, 0], 3),
    ([], 0), ([2, 1, 0], 2), ([3, 0, 1, 0], 3), ([], 0), ([2, 0, 1, 0], 2),
    ([4, 1, 3, 1, 2, 1], 4), ([], 0), ([0, 1, 3, 0], 0), ([4, 3, 0, 1], 4), ([], 0),
    ([0, 3, 1, 0], 0), ([3, 2, 0, 1], 3), ([], 0), ([0, 2, 1, 0], 0), ([4, 1, 0, 3, 1], 4),
    ([], 0), ([0, 1, 3, 0, 1], 0), ([3, 0, 2, 0, 1], 3), ([], 0), ([1, 2, 0, 3, 1], 1),
    ([4, 0, 3, 2, 1], 4), ([], 0), ([1, 4, 3, 0], 1), ([4, 1, 3, 0], 4), ([], 0),
    ([2, 1, 3, 0], 2), ([4, 3, 1, 0], 4), ([], 0), ([2, 3, 1, 0], 2), ([3, 2, 1, 0], 3),
    ([], 0), ([1, 0, 3, 0, 1, 0], 1), ([4, 3, 0, 1, 0], 4), ([], 0), ([2, 3, 0, 1, 0], 2),
    ([3, 2, 0, 1, 0], 3), ([], 0), ([1, 0, 2, 0, 1, 0], 1), ([4, 1, 3, 1, 0], 4), ([], 0),
    ([2, 1, 3, 1, 0], 2), ([4, 0, 3, 0, 2, 1], 4), ([], 0), ([1, 2, 3, 0, 1], 1), ([3, 1, 2, 0, 1], 3),
    ([], 0), ([1, 0, 4, 3, 0], 1), ([3, 1, 4, 3, 0], 3), ([], 0), ([1, 2, 0, 3, 0, 1], 1),
    ([4, 0, 1, 3, 0], 4), ([], 0), ([1, 4, 3, 1, 0], 1), ([3, 2, 1, 3, 0], 3), ([], 0),
    ([1, 2, 3, 1, 0], 1), ([4, 0, 3, 1, 0], 4), ([], 0), ([1, 3, 2, 1, 0], 1), ([4, 0, 3, 0, 1, 0], 4),
    ([], 0), ([0, 2, 1, 3, 0], 0), ([3, 0, 2, 1, 0], 3), ([], 0), ([0, 4, 3, 1, 0], 0),
    ([3, 0, 2, 0, 1, 0], 3), ([], 0), ([0, 2, 3, 1, 0], 0), ([4, 2, 3, 2, 0, 1], 4), ([], 0),
    ([0, 3, 2, 1, 0], 0), ([4, 1, 0, 4, 3, 0], 4), ([], 0), ([2, 1, 4, 3, 0], 2), ([3, 1, 4, 1, 3, 0], 3),
    ([], 0), ([2, 4, 1, 3, 0], 2), ([4, 2, 1, 3, 0], 4), ([], 0), ([1, 3, 4, 3, 1, 0], 1),
    ([4, 0, 1, 3, 1, 0], 4), ([], 0), ([2, 4, 3, 1, 0], 2), ([4, 2, 3, 1, 0], 4), ([], 0),
    ([1, 2, 3, 2, 1, 0], 1), ([4, 3, 2, 1, 0], 4), ([], 0), ([0, 4, 1, 3, 1, 0], 0), ([3, 2, 0, 3, 1, 0], 3),
    ([], 0), ([0, 2, 1, 3, 1, 0], 0), ([3, 1, 4, 3, 1, 0], 3), ([], 0), ([2, 4, 3, 0, 1, 0], 2),
    ([4, 2, 3, 0, 1, 0], 4), ([], 0), ([0, 2, 3, 2, 1, 0], 0), ([4, 3, 2, 0, 1, 0], 4), ([], 0),
    ([2, 1, 3, 2, 1, 0], 2), ([4, 0, 3, 0, 2, 0, 1], 4), ([], 0), ([1, 3, 4, 1, 3, 1, 0], 1), ([3, 4, 0, 1, 3, 0], 3),
    ([], 0), ([2, 4, 1, 3, 1, 0], 2), ([4, 2, 1, 3, 1, 0], 4), ([], 0), ([2, 3, 4, 3, 1, 0], 2),
    ([3, 1, 0, 2, 1, 0], 3), ([], 0), ([1, 4, 0, 3, 1, 0], 1), ([4, 2, 3, 2, 1, 0], 4), ([], 0),
    ([1, 2, 0, 3, 1, 0], 1), ([3, 0, 2, 3, 1, 0], 3), ([], 0), ([2, 0, 3, 2, 1, 0], 2), ([3, 0, 4, 3, 0, 1, 0], 3),
    ([], 0), ([2, 1, 0, 4, 3, 0], 2), ([3, 0, 1, 4, 3, 0], 3), ([], 0), ([1, 3, 0, 2, 1, 0], 1),
    ([4, 2, 1, 4, 3, 0], 4), ([], 0), ([1, 2, 4, 1, 3, 0], 1), ([3, 0, 4, 1, 3, 0], 3), ([], 0),
    ([0, 1, 4, 3, 1, 0], 0), ([4, 2, 0, 1, 3, 0], 4), ([], 0), ([1, 0, 2, 0, 1, 3, 0], 1), ([3, 0, 2, 1, 3, 0], 3),
    ([], 0), ([0, 1, 2, 3, 1, 0], 0), ([3, 2, 4, 3, 1, 0], 3), ([], 0), ([1, 2, 0, 1, 3, 1, 0], 1),
    ([3, 4, 2, 3, 1, 0], 3), ([], 0), ([0, 1, 3, 2, 1, 0], 0), ([4, 2, 0, 3, 1, 0], 4), ([], 0),
    ([2, 3, 1, 0, 3, 1, 0], 2), ([4, 3, 2, 1, 3, 0], 4), ([], 0), ([1, 0, 3, 2, 1, 0], 1), ([3, 2, 1, 4, 3, 0], 3),
    ([], 0), ([1, 0, 4, 3, 0, 1, 0], 1), ([4, 3, 0, 2, 1, 0], 4), ([], 0), ([2, 0, 4, 1, 3, 0], 2),
    ([3, 2, 4, 1, 3, 0], 3), ([], 0), ([0, 2, 1, 4, 3, 0], 0), ([4, 1, 3, 2, 1, 0], 4), ([], 0),
    ([0, 1, 3, 2, 0, 1, 0], 0), ([3, 2, 1, 0, 2, 1, 0], 3), ([], 0), ([1, 2, 4, 3, 1, 0], 1), ([3, 0, 2, 1, 3, 1, 0], 3),
    ([], 0), ([1, 4, 2, 3, 1, 0], 1), ([4, 3, 0, 4, 3, 1, 0], 4), ([], 0), ([2, 1, 0, 3, 4, 3, 0], 2),
    ([4, 0, 2, 3, 1, 0], 4), ([], 0), ([1, 4, 3, 2, 1, 0], 1), ([4, 1, 3, 1, 2, 1, 0], 4), ([], 0),
    ([0, 2, 4, 3, 1, 0], 0), ([4, 0, 3, 2, 1, 0], 4), ([], 0), ([0, 4, 2, 3, 1, 0], 0), ([3, 2, 0, 3, 2, 1, 0], 3),
    ([], 0), ([2, 0, 4, 3, 0, 1, 0], 2), ([4, 1, 3, 2, 0, 1, 0], 4), ([], 0), ([0, 4, 3, 2, 1, 0], 0),
    ([4, 0, 2, 3, 0, 1, 0], 4), ([], 0), ([1, 2, 4, 3, 0, 1, 0], 1), ([3, 4, 2, 1, 3, 1, 0], 3), ([], 0),
    ([1, 4, 2, 3, 0, 1, 0], 1), ([4, 0, 3, 2, 0, 1, 0], 4), ([], 0), ([0, 2, 4, 3, 0, 1, 0], 0), ([3, 2, 4, 2, 3, 1, 0], 3),
    ([], 0), ([1, 4, 3, 2, 0, 1, 0], 1), ([3, 0, 2, 4, 3, 0, 1], 3), ([], 0), ([2, 3, 4, 3, 2, 1, 0], 2),
    ([4, 0, 2, 0, 3, 1, 0], 4), ([], 0), ([0, 4, 3, 2, 0, 1, 0], 0), ([3, 2, 1, 4, 1, 3, 0], 3), ([], 0),
    ([1, 3, 2, 0, 3, 1, 0], 1), ([3, 0, 1, 3, 2, 1, 0], 3), ([], 0), ([0, 1, 3, 0, 2, 1, 0], 0), ([4, 0, 3, 0, 2, 1, 0], 4),
    ([], 0), ([0, 2, 1, 4, 1, 3, 0], 0), ([4, 1, 2, 3, 2, 1, 0], 4), ([], 0), ([2, 0, 4, 1, 3, 1, 0], 2),
    ([4, 2, 1, 4, 3, 1, 0], 4), ([], 0), ([1, 2, 3, 0, 2, 1, 0], 1), ([3, 1, 2, 0, 3, 1, 0], 3), ([], 0),
    ([2, 4, 1, 2, 3, 1, 0], 2), ([4, 3, 2, 4, 3, 1, 0], 4), ([], 0), ([0, 2, 4, 1, 3, 1, 0], 0), ([3, 1, 0, 3, 2, 1, 0], 3),
    ([], 0), ([1, 4, 2, 3, 2, 1, 0], 1), ([3, 2, 4, 3, 2, 1, 0], 3), ([], 0), ([1, 3, 4, 3, 2, 1, 0], 1),
    ([3, 4, 1, 3, 2, 1, 0], 3), ([], 0), ([2, 1, 3, 0, 2, 1, 0], 2), ([4, 3, 2, 0, 3, 1, 0], 4), ([], 0),
    ([0, 2, 4, 0, 3, 1, 0], 0), ([4, 3, 0, 1, 4, 3, 0], 4), ([], 0), ([0, 4, 2, 3, 2, 1, 0], 0), ([4, 0, 1, 3, 2, 0, 1], 4),
    ([], 0), ([0, 2, 1, 3, 2, 1, 0], 0), ([3, 0, 1, 4, 3, 1, 0], 3), ([], 0), ([1, 0, 3, 2, 1, 3, 0], 1),
    ([4, 2, 3, 0, 2, 1, 0], 4), ([], 0), ([1, 3, 0, 4, 3, 1, 0], 1), ([4, 3, 1, 0, 2, 1, 0], 4), ([], 0),
    ([0, 4, 3, 0, 2, 1, 0], 0), ([4, 3, 1, 2, 3, 1, 0], 4), ([], 0), ([2, 0, 4, 1, 3, 0, 1, 0], 2), ([3, 0, 1, 2, 3, 1, 0], 3),
    ([], 0), ([2, 4, 0, 2, 3, 1, 0], 2), ([4, 2, 1, 3, 2, 1, 0], 4), ([], 0), ([1, 3, 0, 2, 3, 1, 0], 1),
    ([3, 4, 2, 0, 3, 1, 0], 3), ([], 0), ([2, 0, 1, 3, 2, 1, 0], 2), ([3, 2, 4, 0, 1, 3, 0], 3), ([], 0),
    ([1, 2, 0, 3, 2, 1, 0], 1), ([3, 4, 0, 3, 2, 1, 0], 3), ([], 0), ([2, 1, 4, 0, 3, 1, 0], 2), ([3, 2, 1, 4, 3, 1, 0], 3)
  ]
  have hc : ∀ k : Fin 300,
      let x : ℤ := (k.val : ℤ) + 1
      let entry := entries[k.val]!
      x ≠ 3 ∧ (x % 3 = 0 ∨ x % 3 = 2) →
        columnAfter bends entry.1 entry.2 = x ∧ columnAfter weightedHeights entry.1 entry.2 ≠ 0 := by
    dsimp only [entries]
    decide +kernel
  let k : Fin 300 := ⟨(b - 1).toNat, by omega⟩
  have he : (k.val : ℤ) + 1 = b := by dsimp [k]; omega
  have hk : (k.val : ℤ) + 1 ≠ 3 ∧
      (((k.val : ℤ) + 1) % 3 = 0 ∨ ((k.val : ℤ) + 1) % 3 = 2) := by
    rw [he]
    exact ⟨hthree, hres⟩
  obtain ⟨hb, hh⟩ := hc k hk
  exact ⟨entries[k.val]!.1, entries[k.val]!.2, hb.trans he, hh⟩

/-- Geometry still needed for the exclusion of the enclosing sphere and bend three. -/
def H1 : Prop := ∀ b : ℤ, occursOffPlane b → 0 < b ∧ b ≠ 3

/-- The class two bends beyond the checked range and outside one explicit reflection family. -/
def H2 : Prop := ∀ b : ℤ, 300 < b → b % 3 = 2 →
    (∀ t : ℕ, b ≠ 2 + 9 * (t : ℤ) ^ 2) → occursOffPlane b

/-- The class zero bends beyond the checked range and outside the other reflection family. -/
def H3 : Prop := ∀ b : ℤ, 300 < b → b % 3 = 0 →
    (∀ t : ℕ, 0 < t → b ≠ 3 + 3 * (t : ℤ) + 9 * (t : ℤ) ^ 2) → occursOffPlane b

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a046160.main := by
  intro h1 h2 h3 b
  constructor
  · intro hb
    exact ⟨(h1 b hb).1, (h1 b hb).2, bend_residue hb⟩
  · rintro ⟨hpos, hthree, hres⟩
    by_cases h : b ≤ 300
    · exact small_bends b hpos h hthree hres
    rcases hres with hzero | htwo
    · by_cases hx : ∃ t : ℕ, 0 < t ∧ b = 3 + 3 * (t : ℤ) + 9 * (t : ℤ) ^ 2
      · obtain ⟨t, ht, rfl⟩ := hx
        exact family_zero t ht
      · exact h3 b (lt_of_not_ge h) hzero fun t ht he => hx ⟨t, ht, he⟩
    · by_cases hx : ∃ t : ℕ, b = 2 + 9 * (t : ℤ) ^ 2
      · obtain ⟨t, rfl⟩ := hx
        exact family_two t
      · exact h2 b (lt_of_not_ge h) htwo fun t he => hx ⟨t, he⟩

end OMA.R_oeis_a046160_R1
