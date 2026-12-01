import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4522 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 13, 14} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel)) := by
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 4 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
    @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  let rel : Finset (Fin 4 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 13, 14} : Finset Nat) ↔ (0 : Nat) = 1))
  change ¬ (rel = hull 4 rel)
  intro heq
  let x : Fin 4 → Bool := fun i => decide (i = 0)
  let p0 : Fin 4 → Bool := fun _ => false
  let p4 : Fin 4 → Bool := fun i => decide (i = 2)
  let p5 : Fin 4 → Bool := fun i => decide (i = 0 ∨ i = 2)
  let c : (Fin 4 → Bool) → ZMod 4 := fun p =>
    if p = p0 then 1 else if p = p4 then 3 else if p = p5 then 1 else 0
  have hx : x ∈ hull 4 rel := by
    simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨c, ?_, ?_⟩ <;> decide
  have hnot : x ∉ rel := by decide
  have hx' : x ∈ rel := by rw [heq]; exact hx
  exact hnot hx'
