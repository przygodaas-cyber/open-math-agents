import Init

namespace CyclicExtension

def compatible (q a b c : Nat) : Bool :=
  (a + c) % q != (2*b) % q &&
  (a + b) % q != (2*c) % q &&
  (b + c) % q != (2*a) % q

def search (q : Nat) : Nat → List Nat → List Nat → Nat → Bool
  | _, _, _, 0 => true
  | 0, _, _, _+1 => false
  | _+1, _, [], _+1 => false
  | fuel+1, chosen, x::xs, k+1 =>
    if k > xs.length then false
    else
      let compatibleTail := xs.filter fun y => chosen.all fun z => compatible q x y z
      search q fuel (x::chosen) compatibleTail k || search q fuel chosen xs (k+1)

def possible (q : Nat) (candidates : List Nat) (k : Nat) : Bool :=
  search q candidates.length [] candidates k


/-- Each triple with a previously selected element, the current element and
a later element must avoid the three midpoint equalities. -/
def FreeExtension (q : Nat) (previous : List Nat) : List Nat → Prop
  | [] => True
  | x::xs =>
    (∀ y ∈ xs, ∀ z ∈ previous, compatible q x y z = true) ∧
      FreeExtension q (x::previous) xs

theorem search_complete {q fuel : Nat} {previous available witness : List Nat}
    (hs : witness.Sublist available) (hf : FreeExtension q previous witness)
    (hn : available.length ≤ fuel) :
    search q fuel previous available witness.length = true := by
  induction fuel generalizing previous available witness with
  | zero =>
    have hwl := hs.length_le
    have hw : witness = [] := List.length_eq_zero_iff.mp (by omega)
    subst witness
    rfl
  | succ fuel ih =>
    cases witness with
    | nil => rfl
    | cons x xs =>
      cases available with
      | nil => have hwl := hs.length_le; simp at hwl
      | cons a available =>
        have hwl := hs.length_le
        have hcut : ¬ xs.length > available.length := by simp at hwl; omega
        simp only [List.length_cons, search, if_neg hcut, Bool.or_eq_true] 
        cases hs with
        | cons _ hs =>
          right
          exact ih hs hf (by simp at hn; omega)
        | cons_cons _ hs =>
          left
          let keep := fun y => previous.all fun z => compatible q x y z
          have hsub := hs.filter keep
          have hw : xs.filter keep = xs := List.filter_eq_self.mpr fun y hy =>
            List.all_eq_true.mpr (hf.1 y hy)
          rw [hw] at hsub
          apply ih hsub hf.2
          have hb := List.length_filter_le keep available
          simp at hn
          omega

theorem FreeExtension.take {q : Nat} {previous witness : List Nat}
    (hf : FreeExtension q previous witness) (k : Nat) :
    FreeExtension q previous (witness.take k) := by
  induction k generalizing previous witness with
  | zero => trivial
  | succ k ih =>
    cases witness with
    | nil => trivial
    | cons x xs =>
      exact ⟨fun y hy => hf.1 y (List.mem_of_mem_take hy), ih hf.2⟩

theorem bound_of_search_false {q k : Nat} {previous available witness : List Nat}
    (h : search q available.length previous available (k+1) = false)
    (hs : witness.Sublist available) (hf : FreeExtension q previous witness) :
    witness.length ≤ k := by
  apply Nat.le_of_not_gt
  intro hlarge
  have ht := search_complete ((List.take_sublist (k+1) witness).trans hs) (hf.take (k+1))
    (Nat.le_refl available.length)
  have hlen : (witness.take (k+1)).length = k+1 := by
    simp [List.length_take, Nat.min_eq_left (by omega : k+1 ≤ witness.length)]
  rw [hlen,h] at ht
  contradiction

theorem reduced9 : possible 9 [3,4,5,6] 4 = false := by decide +kernel
theorem reduced15 : possible 15 [3,5,6,9,10,12] 5 = false := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem reduced61 :
    possible 61 [0,2,5,6,7,13,15,16,18,21,22,39,40,43,45,46,48,54,55,56,59] 12 = false := by
  decide +kernel


theorem max_61 {s : List Nat}
    (hs : s.Sublist [0,2,5,6,7,13,15,16,18,21,22,39,40,43,45,46,48,54,55,56,59])
    (hf : FreeExtension 61 [] s) : s.length ≤ 11 :=
  bound_of_search_false reduced61 hs hf

theorem max_9 {s : List Nat} (hs : s.Sublist [3,4,5,6]) (hf : FreeExtension 9 [] s) :
    s.length ≤ 3 := bound_of_search_false reduced9 hs hf

theorem max_15 {s : List Nat} (hs : s.Sublist [3,5,6,9,10,12]) (hf : FreeExtension 15 [] s) :
    s.length ≤ 4 := bound_of_search_false reduced15 hs hf

def freeCheck (q : Nat) (previous : List Nat) : List Nat → Bool
  | [] => true
  | x::xs => xs.all (fun y => previous.all fun z => compatible q x y z) &&
      freeCheck q (x::previous) xs

theorem freeCheck_iff (q : Nat) (previous witness : List Nat) :
    freeCheck q previous witness = true ↔ FreeExtension q previous witness := by
  induction witness generalizing previous with
  | nil => simp [freeCheck, FreeExtension]
  | cons x xs ih => simp [freeCheck, FreeExtension, ih]

theorem attain_9 : FreeExtension 9 [] [3,4,6] := (freeCheck_iff _ _ _).mp (by decide +kernel)

theorem attain_15 : FreeExtension 15 [] [3,5,6,10] := (freeCheck_iff _ _ _).mp (by decide +kernel)

theorem attain_61 : FreeExtension 61 [] [0,2,5,6,15,16,18,22,40,48,54] :=
  (freeCheck_iff _ _ _).mp (by decide +kernel)

end CyclicExtension
#print axioms CyclicExtension.max_61
#print axioms CyclicExtension.attain_61
