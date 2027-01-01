module

public import W1Infinity.Boxes.Octants.OctantMatrix

/-!
# A uniform bound on the order of the characters

The adapted basis can vary with the field. Its degrees stay
in the chosen box, so the order bound is independent of the
field and the choice of basis.
-/

@[expose] public section

namespace VertexAlgebraTools.Octant

open Triples

private theorem bound_cube {G H K : Type*} [Fintype G] [Field K] {D : System K G H}
    {w : System.Grading D (Option (Fin 3))} {M n p : ℕ} (hw : w.inc = inc)
    (hc : ∀ j i, -(M : ℤ)-1 ≤ w.col j i ∧ w.col j i ≤ (M : ℤ)+1)
    (hp : 2*(M+n+1) < p) : w.Separates n p := by
  have hb (d) (hd : d ∈ w.cube n) (i) :
      -(M : ℤ)-1 ≤ d i ∧ d i ≤ (M : ℤ)+n+1 := by
    obtain ⟨⟨j, u⟩, _, rfl⟩ := Finset.mem_image.mp hd
    change -(M : ℤ)-1 ≤ w.col j i + w.inc (fun a => (u a).val) i ∧
      w.col j i + w.inc (fun a => (u a).val) i ≤ (M : ℤ)+n+1
    rw [hw]
    have e := hc j i
    cases i with
    | none =>
      change -(M : ℤ)-1 ≤ w.col j none + 0 ∧ w.col j none + 0 ≤ (M : ℤ)+n+1
      omega
    | some i =>
      change -(M : ℤ)-1 ≤ w.col j (some i) + ((u i).val : ℤ) ∧
        w.col j (some i) + ((u i).val : ℤ) ≤ (M : ℤ)+n+1
      omega
  intro d hd e he i
  have := hb d hd i
  have := hb e he i
  omega

variable {G : Type*} [Fintype G] [Nonempty G] {g : G → Exponent} {K : Type*} [Field K]
  {M n p : ℕ} [Fact p.Prime] [Finite K]

/-- Uniform congruence at the degree being counted, including degree zero. -/
theorem Adapted.congruence (A : Adapted g (fun _ => M) K)
    (hg : ∀ j i, g j i ≤ M) {ω : Kˣ} (ho : orderOf ω = p) (hp : 2*(M+n+1) < p) :
    Nat.card (A.grading.Graded n n) ≡ Nat.card (A.grading.trans.Graded n n) [MOD p] := by
  refine A.grading.transpose_mod A.card ho (bound_cube (w := A.grading) rfl ?_ hp)
    (bound_cube (w := A.grading.trans) rfl ?_ hp) le_rfl
  · intro j i
    cases i with
    | none => change -(M : ℤ)-1 ≤ 0 ∧ 0 ≤ (M : ℤ)+1; omega
    | some i =>
      have := hg j i
      change -(M : ℤ)-1 ≤ (g j i : ℤ) ∧ (g j i : ℤ) ≤ (M : ℤ)+1
      omega
  · rintro (_|j) i
    · change -(M : ℤ)-1 ≤ -tag i ∧ -tag i ≤ (M : ℤ)+1
      cases i <;> simp [tag] <;> omega
    · cases i with
      | none => change -(M : ℤ)-1 ≤ -0 ∧ -0 ≤ (M : ℤ)+1; omega
      | some i =>
        have h : A.degree j i ≤ M := A.bound j i
        change -(M : ℤ)-1 ≤ -(A.degree j i : ℤ) ∧ -(A.degree j i : ℤ) ≤ (M : ℤ)+1
        omega

end VertexAlgebraTools.Octant
