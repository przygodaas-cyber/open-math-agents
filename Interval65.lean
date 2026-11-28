import Mathlib.Combinatorics.Additive.AP.Three.Defs

namespace Erdos142Interval

/-- For each possible first and middle element, exclude the forced last term. -/
def checkPairs (s : List ℕ) (mask : ℕ) : Bool :=
  s.all fun a => s.all fun b =>
    (a == b) || (2 * b < a) || !mask.testBit (2 * b - a)

theorem checkPairs_sound (s : List ℕ) (mask : ℕ)
    (hm : s.all mask.testBit = true) (h : checkPairs s mask = true) :
    ThreeAPFree (s.toFinset : Set ℕ) := by
  intro a ha b hb c hc heq
  have ha' : a ∈ s := List.mem_toFinset.mp ha
  have hb' : b ∈ s := List.mem_toFinset.mp hb
  have hc' : c ∈ s := List.mem_toFinset.mp hc
  have row := List.all_eq_true.mp h a ha'
  have entry := List.all_eq_true.mp row b hb'
  have bit := List.all_eq_true.mp hm c hc'
  by_contra hab
  have bound : ¬ 2 * b < a := by omega
  have hcEq : 2 * b - a = c := by omega
  change ((a == b) || decide (2 * b < a) || !mask.testBit (2 * b - a)) = true at entry
  simp [hab, bound, hcEq, bit] at entry

/-- Start from Hennyrick’s modulus-591 mask (Left to Solve note 183882).
Shift by −571, keep residues below 544, and add nine points. -/
def witness : List ℕ :=
  [0, 6, 9, 16, 20, 21, 25, 37, 39, 46, 48, 52, 61, 82, 91, 115, 163,
   186, 187, 196, 198, 208, 216, 226, 231, 237, 238, 247, 271, 285, 294,
   300, 319, 321, 327, 330, 343, 345, 373, 378, 381, 382, 388, 397,
   408, 409, 420, 447, 450, 463, 466, 472, 483, 484, 498, 501, 507,
   511, 514, 528, 532, 534, 537, 541, 543]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 7000000 in
theorem lower_bound_544 : 65 ≤ rothNumberNat 544 := by
  apply ThreeAPFree.le_rothNumberNat witness.toFinset
  · apply checkPairs_sound _ 36512376018701619748644827580984778517530671835038740749342223405965860270329134054268532052977214755136305515993110675776522467823351300318865384392312887354393153 <;> decide +kernel
  · have h : witness.all (fun x => decide (x < 544)) = true := by decide +kernel
    intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp h x (List.mem_toFinset.mp hx))
  · decide +kernel

end Erdos142Interval
#print axioms Erdos142Interval.lower_bound_544
