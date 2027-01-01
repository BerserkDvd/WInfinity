module

public import W1Infinity.Boxes.OneLeg.StepDegrees
import Mathlib.Algebra.CharP.Algebra

/-!
# A simultaneous eigenbasis in the graded cyclic space

The transition argument gives eigenvectors in the ambient module.
They are independent by their distinct eigenvalues. In each degree
their span contains the original homogeneous basis vectors.
-/

@[expose] public section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools GeneratingFunctions Polynomial

variable {I K M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  {S : Submodule K M} (b : Module.Basis I K S) (w : I → ℕ)
  {D : Module.End K S} {h a c : K} {E F Ψ : ℕ → Module.End K M} {χ : I → ℕ → K}

omit [Algebra ℚ K] in
private theorem lift_basis {y : I → M} (hi : Function.Injective χ)
    (hm : ∀ i, y i ∈ piece b w (w i)) (hn : ∀ i, y i ≠ 0)
    (he : ∀ i n, Ψ n (y i) = χ i n • y i)
    (hs : ∀ n : ℕ, FullWeight Ψ χ y {j | w j = n} (piece b w n)) :
    ∃ t : Module.Basis I K S, ∀ i n, Ψ n (t i).val = χ i n • (t i).val := by
  have hy (i) : y i ∈ S := by
    obtain ⟨x, _, hx⟩ := hm i
    exact hx ▸ x.property
  let t : I → S := fun i => ⟨y i, hy i⟩
  have ht : LinearIndependent K t := .of_comp S.subtype (linearIndepOn_univ_iff.mp
    (VertexAlgebraTools.linearIndepOn_of_eigenvalues (fun i _ => hn i) (fun i _ => he i) hi.injOn))
  have hsp : ⊤ ≤ Submodule.span K (Set.range t) := by
    rw [← b.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have e : (b i).val ∈ piece b w (w i) :=
      ⟨b i, Submodule.subset_span ⟨i, rfl, rfl⟩, rfl⟩
    have h1 : Submodule.span K (Set.range fun j : {j | w j = w i} => y j) ≤
        Submodule.map S.subtype (Submodule.span K (Set.range t)) := by
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨t j, ⟨j, rfl⟩, rfl⟩
    obtain ⟨x, hx, he⟩ := h1 ((hs (w i)).span e)
    exact (S.subtype_injective he) ▸ hx
  refine ⟨Module.Basis.mk ht hsp, fun i n => ?_⟩
  rw [Module.Basis.mk_apply]
  exact he i n

/-- Passing from a homogeneous basis to a joint eigenbasis with a prescribed spectrum. -/
theorem joint_basis [∀ n, Finite {i // w i = n}]
    (hY : Relations (sigma₂ a c) (sigma₃ a c) E F Ψ)
    (hd : ∀ x : S, (D x).val = Ψ 2 x.val)
    (hb : ∀ i, relativeDegree h D (b i) = (w i : K) • b i)
    (he : ∀ x ∈ S, ∀ p, polyOp E (X*p) x ∈ S) (hf : ∀ x ∈ S, F 0 x ∈ S)
    (hσ : sigma₃ a c ≠ 0) (hs : StepSpectrum a c w χ)
    (h0 : ∀ i, w i = 0 → ∃ y ∈ S, y ≠ 0 ∧ Ψ 2 y = h • y ∧ ∀ r, Ψ r y = χ i r • y) :
    ∃ t : Module.Basis I K S, ∀ i n, Ψ n (t i).val = χ i n • (t i).val := by
  have _ : CharZero K := algebraRat.charZero K
  have g := step_grading b w hY hd hb he hf
  have hz (i) (hi : w i = 0) : ∃ y ∈ piece b w (0 : ℕ), y ≠ 0 ∧ ∀ r, Ψ r y = χ i r • y := by
    obtain ⟨y, hy, hne, h2, hψ⟩ := h0 i hi
    exact ⟨y, (mem_piece b w hd hb _ _).mpr ⟨hy, by simpa using h2⟩, hne, hψ⟩
  obtain ⟨y, hm, hn, hψ, hsp⟩ := hs.states hσ hY g hz
  exact lift_basis b w hs.inj hm hn hψ hsp

end W1Infinity.Yangian.Shifted
