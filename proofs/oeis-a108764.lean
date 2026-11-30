import OMAStatements.S_oeis_a108764
import Mathlib

namespace OMA.A108764Draft

open OMA.S_oeis_a108764

private lemma encode_eq (r : ℕ × ℕ) (p : ℕ)
    (hvalid : validNumerator r p)
    (hmin : ∀ q ∈ Finset.range p, ¬ validNumerator r q) :
    encode r = p * partner r p := by
  let s : Set ℕ := {q | validNumerator r q}
  have hm : sInf s ∈ s := Nat.sInf_mem ⟨p, hvalid⟩
  have hi : sInf s = p := by
    apply le_antisymm (Nat.sInf_le hvalid)
    by_contra! h
    exact hmin _ (Finset.mem_range.mpr h) hm
  change (if sInf s = 0 then 1 else sInf s * partner r (sInf s)) = _
  rw [hi, if_neg hvalid.1.ne_zero]

private lemma length_filter_map {α β : Type*} (l : List α) (f : α → β) (p : β → Bool) :
    (l.filter (fun x => p (f x))).length = ((l.map f).filter p).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p (f a) = true <;> simp [h, ih]

private theorem codes :
    positivePairs.map encode = [4, 10, 15, 33, 6, 133, 209, 22, 667, 65, 589, 39, 1189, 14, 91, 57] := by
  have hpairs : positivePairs = [(1, 1), (2, 1), (3, 2), (3, 1), (4, 3), (5, 2), (5, 3), (4, 1), (5, 4), (7, 3), (8, 5), (7, 2), (7, 5), (8, 3), (7, 4), (5, 1)] := by decide
  rw [hpairs]
  change [encode (1, 1), encode (2, 1), encode (3, 2), encode (3, 1), encode (4, 3), encode (5, 2), encode (5, 3), encode (4, 1), encode (5, 4), encode (7, 3), encode (8, 5), encode (7, 2), encode (7, 5), encode (8, 3), encode (7, 4), encode (5, 1)] = [4, 10, 15, 33, 6, 133, 209, 22, 667, 65, 589, 39, 1189, 14, 91, 57]
  rw [encode_eq (1, 1) 2 (by decide) (by decide),
    encode_eq (2, 1) 5 (by decide) (by decide),
    encode_eq (3, 2) 5 (by decide) (by decide),
    encode_eq (3, 1) 11 (by decide) (by decide),
    encode_eq (4, 3) 3 (by decide) (by decide),
    encode_eq (5, 2) 19 (by decide) (by decide),
    encode_eq (5, 3) 19 (by decide) (by decide),
    encode_eq (4, 1) 11 (by decide) (by decide),
    encode_eq (5, 4) 29 (by decide) (by decide),
    encode_eq (7, 3) 13 (by decide) (by decide),
    encode_eq (8, 5) 31 (by decide) (by decide),
    encode_eq (7, 2) 13 (by decide) (by decide),
    encode_eq (7, 5) 41 (by decide) (by decide),
    encode_eq (8, 3) 7 (by decide) (by decide),
    encode_eq (7, 4) 13 (by decide) (by decide),
    encode_eq (5, 1) 19 (by decide) (by decide)] <;> decide

private lemma factor_mem (p q : ℕ) (hp : p ∈ supersingularPrimes)
    (hq : q ∈ supersingularPrimes) : p * q ∈ semiprimes :=
  Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

end OMA.A108764Draft

open OMA.S_oeis_a108764 OMA.A108764Draft in
set_option maxRecDepth 1024 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a108764.main) := by
  intro h
  change (positivePairs.filter fun r => decide (encode r ∈ semiprimes)).length = 13 at h
  rw [length_filter_map positivePairs encode (fun n => decide (n ∈ semiprimes)), codes] at h
  have h4 : 4 ∈ semiprimes := factor_mem 2 2 (by decide) (by decide)
  have h10 : 10 ∈ semiprimes := factor_mem 5 2 (by decide) (by decide)
  have h15 : 15 ∈ semiprimes := factor_mem 5 3 (by decide) (by decide)
  have h33 : 33 ∈ semiprimes := factor_mem 11 3 (by decide) (by decide)
  have h6 : 6 ∈ semiprimes := factor_mem 3 2 (by decide) (by decide)
  have h133 : 133 ∈ semiprimes := factor_mem 19 7 (by decide) (by decide)
  have h209 : 209 ∈ semiprimes := factor_mem 19 11 (by decide) (by decide)
  have h22 : 22 ∈ semiprimes := factor_mem 11 2 (by decide) (by decide)
  have h667 : 667 ∈ semiprimes := factor_mem 29 23 (by decide) (by decide)
  have h65 : 65 ∈ semiprimes := factor_mem 13 5 (by decide) (by decide)
  have h589 : 589 ∈ semiprimes := factor_mem 31 19 (by decide) (by decide)
  have h39 : 39 ∈ semiprimes := factor_mem 13 3 (by decide) (by decide)
  have h1189 : 1189 ∈ semiprimes := factor_mem 41 29 (by decide) (by decide)
  have h14 : 14 ∈ semiprimes := factor_mem 7 2 (by decide) (by decide)
  have h91 : 91 ∈ semiprimes := factor_mem 13 7 (by decide) (by decide)
  have h57 : 57 ∈ semiprimes := factor_mem 19 3 (by decide) (by decide)
  have hcount : ([4, 10, 15, 33, 6, 133, 209, 22, 667, 65, 589, 39, 1189, 14, 91, 57].filter fun n => decide (n ∈ semiprimes)).length = 16 := by
    simp [h4, h10, h15, h33, h6, h133, h209, h22, h667, h65, h589, h39, h1189, h14, h91, h57]
  omega
