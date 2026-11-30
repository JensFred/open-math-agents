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

private theorem index_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> decide

-- The braid identity applies to both the bend and the weighted-height column.
set_option maxHeartbeats 3000000 in
private theorem reflect_braid (c : Column) (i j : Fin 5) :
    reflect (reflect (reflect c i) j) i = reflect (reflect (reflect c j) i) j := by
  funext k
  rcases index_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases index_cases j with rfl | rfl | rfl | rfl | rfl <;>
    rcases index_cases k with rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [reflect_coordinate, reflect_other] <;> ring

private theorem reflect_involutive (c : Column) (i : Fin 5) :
    reflect (reflect c i) i = c := by
  funext k
  rcases index_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases index_cases k with rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [reflect_coordinate, reflect_other] <;> ring

/-- A last ascending reflection can be moved past a nonascending reflection using
the three-move braid. The intermediate states have smaller height. -/
private theorem ascending_closure {α ι : Type} (R : α → ι → α)
    (height : α → ℤ) (deficit : α → ι → ℤ) (seed : α)
    (hroot : 0 < height seed)
    (hfixed : ∀ i, deficit seed i ≤ 0 → R seed i = seed)
    (increase : ∀ s i, height (R s i) = height s + deficit s i)
    (flip : ∀ s i, deficit (R s i) i = -deficit s i)
    (shift : ∀ s i j, i ≠ j → deficit (R s i) j = deficit s j + deficit s i)
    (invol : ∀ s i, R (R s i) i = s)
    (braid : ∀ s i j, R (R (R s i) j) i = R (R (R s j) i) j) :
    ∀ s, Relation.ReflTransGen (fun a b => ∃ i, R a i = b ∧ height a < height b) seed s →
      ∀ i, Relation.ReflTransGen (fun a b => ∃ j, R a j = b ∧ height a < height b)
        seed (R s i) := by
  classical
  let edge (a b : α) : Prop := ∃ i, R a i = b ∧ height a < height b
  let good (s : α) : Prop := Relation.ReflTransGen edge seed s
  have root_le : ∀ {s}, good s → height seed ≤ height s := by
    intro s hs
    induction hs with
    | refl => exact le_rfl
    | tail _ h ih =>
      obtain ⟨_, _, hlt⟩ := h
      exact ih.trans hlt.le
  have closed : ∀ m : ℕ, ∀ s, (height s).toNat = m → good s → ∀ i, good (R s i) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro s hm hs i
      by_cases hi : 0 < deficit s i
      · exact hs.tail ⟨i, rfl, by rw [increase]; omega⟩
      have hspos : 0 < height s := hroot.trans_le (root_le hs)
      cases hs with
      | refl =>
        rw [hfixed i (le_of_not_gt hi)]
        exact Relation.ReflTransGen.refl
      | @tail y _ hy hedge =>
        obtain ⟨j, rfl, hlast⟩ := hedge
        by_cases hij : i = j
        · subst i
          simpa only [invol] using hy
        · let z := R y i
          let u := R z j
          let v := R u i
          have hdj : 0 < deficit y j := by rw [increase] at hlast; omega
          have hdi := shift y j i (Ne.symm hij)
          have hzheight : height z = height y + deficit y i := increase y i
          have hzj : deficit z j = deficit (R y j) i := by
            dsimp [z]
            rw [shift y i j hij, hdi]
            ring
          have huh : height u = height z + deficit z j := increase z j
          have hui : deficit u i = deficit y j := by
            dsimp [u]
            rw [shift z j i (Ne.symm hij), hzj, show deficit z i = -deficit y i from flip y i, hdi]
            ring
          have hvh : height v = height u + deficit u i := increase u i
          have hylt : (height y).toNat < m := by omega
          have hzlt : (height z).toNat < m := by omega
          have hult : (height u).toNat < m := by omega
          have hvlt : (height v).toNat < m := by omega
          have hg_z : good z := ih _ hylt y rfl hy i
          have hg_u : good u := ih _ hzlt z rfl hg_z j
          have hg_v : good v := ih _ hult u rfl hg_u i
          have hw := ih _ hvlt v rfl hg_v j
          change good (R (R (R (R y i) j) i) j) at hw
          rw [braid y i j, invol] at hw
          exact hw
  intro s hs i
  exact closed (height s).toNat s rfl hs i

set_option maxHeartbeats 2000000 in
private theorem geometric_exclusions (b : ℤ) (hb : occursOffPlane b) : 0 < b ∧ b ≠ 3 := by
  let R (s : Column × Column) (i : Fin 5) := (reflect s.1 i, reflect s.2 i)
  let height (s : Column × Column) : ℤ := s.1 0 + s.1 1 + s.1 2 + s.1 3 + s.1 4
  let deficit (s : Column × Column) (i : Fin 5) : ℤ := height s - 3 * s.1 i
  let seed : Column × Column := (bends, weightedHeights)
  let edge (a b : Column × Column) : Prop := ∃ i, R a i = b ∧ height a < height b
  let good (s : Column × Column) : Prop := Relation.ReflTransGen edge seed s
  have hry (s : Column × Column) (i : Fin 5) : (R s i).1 i = s.1 i + deficit s i := by
    dsimp only [R, deficit, height]
    rw [reflect_coordinate]
    ring
  have hinc (s : Column × Column) (i : Fin 5) : height (R s i) = height s + deficit s i := by
    dsimp only [height, R, deficit]
    rcases index_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [reflect_coordinate, reflect_other] <;> ring
  have hflip (s : Column × Column) (i : Fin 5) : deficit (R s i) i = -deficit s i := by
    change height (R s i) - 3 * (R s i).1 i = -deficit s i
    rw [hinc, hry]
    dsimp only [deficit]
    ring
  have hshift (s : Column × Column) (i j : Fin 5) (h : i ≠ j) :
      deficit (R s i) j = deficit s j + deficit s i := by
    change height (R s i) - 3 * reflect s.1 i j = deficit s j + deficit s i
    rw [hinc, reflect_other _ (Ne.symm h)]
    dsimp only [deficit]
    ring
  have hfix : ∀ i, deficit seed i ≤ 0 → R seed i = seed := by
    intro i hi
    rcases index_cases i with rfl | rfl | rfl | rfl | rfl
    · have h : deficit seed 0 = 12 := rfl
      omega
    · have h : deficit seed 1 = 3 := rfl
      omega
    · have h : deficit seed 2 = 3 := rfl
      omega
    · apply Prod.ext <;> funext j <;> fin_cases j <;> rfl
    · apply Prod.ext <;> funext j <;> fin_cases j <;> rfl
  have closed : ∀ s, good s → ∀ i, good (R s i) :=
    ascending_closure R height deficit seed (by dsimp [height, seed]; decide +kernel) hfix hinc hflip hshift
      (fun s i => Prod.ext (reflect_involutive s.1 i) (reflect_involutive s.2 i))
      (fun s i j => Prod.ext (reflect_braid s.1 i j) (reflect_braid s.2 i j))
  have orbit : ∀ w, good (columnAfter bends w, columnAfter weightedHeights w) := by
    intro w
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | cons i w ih => exact closed _ ih i
  have coord : ∀ {s}, good s → ∀ i,
      bends i ≤ s.1 i ∧ (s.1 i = bends i → s.2 i = weightedHeights i) := by
    intro s hs
    induction hs with
    | refl => exact fun _ => ⟨le_rfl, fun _ => rfl⟩
    | @tail y _ _ hedge ih =>
      obtain ⟨j, rfl, hj⟩ := hedge
      intro i
      by_cases hij : i = j
      · subst i
        have hl := (ih j).1
        rw [hinc] at hj
        rw [hry]
        exact ⟨by omega, fun h => by omega⟩
      · change bends i ≤ reflect y.1 j i ∧
          (reflect y.1 j i = bends i → reflect y.2 j i = weightedHeights i)
        rw [reflect_other y.1 hij, reflect_other y.2 hij]
        exact ih i
  obtain ⟨w, i, rfl, hh⟩ := hb
  have h := coord (orbit w) i
  have hr := column_residue bends w (by decide) i
  rcases index_cases i with rfl | rfl | rfl | rfl | rfl
  · change (-1 : ℤ) ≤ columnAfter bends w 0 ∧
      (columnAfter bends w 0 = -1 → columnAfter weightedHeights w 0 = 0) at h
    change columnAfter bends w 0 % 3 = 2 at hr
    refine ⟨?_, by omega⟩
    by_contra! hn
    exact hh (h.2 (by omega))
  · change (2 : ℤ) ≤ columnAfter bends w 1 ∧ _ at h
    change columnAfter bends w 1 % 3 = 2 at hr
    exact ⟨by omega, by omega⟩
  · change (2 : ℤ) ≤ columnAfter bends w 2 ∧ _ at h
    change columnAfter bends w 2 % 3 = 2 at hr
    exact ⟨by omega, by omega⟩
  · change (3 : ℤ) ≤ columnAfter bends w 3 ∧
      (columnAfter bends w 3 = 3 → columnAfter weightedHeights w 3 = 0) at h
    exact ⟨by omega, fun he => hh (h.2 he)⟩
  · change (3 : ℤ) ≤ columnAfter bends w 4 ∧
      (columnAfter bends w 4 = 3 → columnAfter weightedHeights w 4 = 0) at h
    exact ⟨by omega, fun he => hh (h.2 he)⟩

/-- The class two bends beyond the checked range and outside one explicit reflection family. -/
def H1 : Prop := ∀ b : ℤ, 300 < b → b % 3 = 2 →
    (∀ t : ℕ, b ≠ 2 + 9 * (t : ℤ) ^ 2) → occursOffPlane b

/-- The class zero bends beyond the checked range and outside the other reflection family. -/
def H2 : Prop := ∀ b : ℤ, 300 < b → b % 3 = 0 →
    (∀ t : ℕ, 0 < t → b ≠ 3 + 3 * (t : ℤ) + 9 * (t : ℤ) ^ 2) → occursOffPlane b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a046160.main := by
  intro h2 h3 b
  constructor
  · intro hb
    exact ⟨(geometric_exclusions b hb).1, (geometric_exclusions b hb).2, bend_residue hb⟩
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
