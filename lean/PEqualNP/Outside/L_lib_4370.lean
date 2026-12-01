import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_lib_4370 : (¬ (let rel : Finset (Fin 7 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 2 rel = rel)) := by
  let rel : Finset (Fin 7 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 7 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
    @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x)) Finset.univ
  change ¬ (hull 2 rel = rel)
  intro heq
  let x : Fin 7 → Bool := fun i => decide (i = 0)
  let p0 : Fin 7 → Bool := fun _ => false
  let p16 : Fin 7 → Bool := fun i => decide (i = 4)
  let p17 : Fin 7 → Bool := fun i => decide (i = 0 ∨ i = 4)
  let c : (Fin 7 → Bool) → ZMod 2 := fun p =>
    if p = p0 ∨ p = p16 ∨ p = p17 then 1 else 0
  have hx : x ∈ hull 2 rel := by
    simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
    change InHull 2 rel x
    refine ⟨c, ?_, ?_⟩ <;> decide
  have hnot : x ∉ rel := by decide
  have hx' : x ∈ rel := by rwa [← heq]
  exact hnot hx'
