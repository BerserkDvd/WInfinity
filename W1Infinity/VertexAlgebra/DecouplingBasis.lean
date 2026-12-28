module

public import W1Infinity.VertexAlgebra.Decoupling
public import W1Infinity.VertexAlgebra.Words
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Free generators of the commutant of a current

Let `a` be a current of invertible level that decouples from the vertex algebra `V`, and let `g₀, g₁, …`
be fields of its commutant. If the ordered monomials in the derivatives of `a, g₀, g₁, …` form a basis
of `V`, then the ordered monomials in the derivatives of `g₀, g₁, …` form a basis of the commutant
(`commutantBasis`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct

/-! ### Words with and without the first letter -/

/-- The letters `0` of a word, as a word in one letter. -/
def currentPart (l : List (ℕ × ℕ)) : List (Fin 1 × ℕ) :=
  (l.filter fun p => p.1 = 0).map fun p => (0, p.2)

/-- The other letters of a word, renumbered from `0`. -/
def otherPart (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (l.filter fun p => p.1 ≠ 0).map fun p => (p.1 - 1, p.2)

/-- All letters of a word lowered by one. -/
def lowerWord (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.map fun p => (p.1 - 1, p.2)

theorem currentPart_eq_nil {l : List (ℕ × ℕ)} : currentPart l = [] ↔ ∀ p ∈ l, p.1 ≠ 0 := by
  unfold currentPart
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  exact forall₂_congr fun p _ => by simp

theorem otherPart_eq {l : List (ℕ × ℕ)} (h : ∀ p ∈ l, p.1 ≠ 0) : otherPart l = lowerWord l := by
  unfold otherPart lowerWord
  rw [List.filter_eq_self.mpr fun p hp => by simpa using h p hp]

section

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  {a : V} {κ : Rˣ} (h : IsCurrent (R := R) a (κ : R)) (h0 : ∀ x : V, prod (𝕜 := R) 0 a x = 0)
  (hnil : ∀ v : V, ∃ N, IsNil R a N v)

/-- The fields `a, g₀, g₁, …`. -/
def withCurrent (a : V) (g : ℕ → (commutantOf R a).carrier) : ℕ → V
  | 0 => a
  | s + 1 => (g s).1

variable (g : ℕ → (commutantOf R a).carrier)

include h h0 hnil in
/-- A word in `a, g₀, g₁, …` is the product of a word in `a` and a word in the other fields. -/
theorem decoupling_words (l : List (ℕ × ℕ)) : decoupling h h0 hnil
    (modeWord R (fun i : Fin 1 => MultiHeisenbergVOA.J (κ := (κ : R)) i) (currentPart l) ⊗ₜ[R]
      modeWord R g (otherPart l)) = modeWord R (withCurrent a g) l := by
  have hE := (decoupling h h0 hnil).isVertexHom
  induction l with
  | nil => exact hE.map_vac
  | cons p l ih =>
    obtain ⟨s, r⟩ := p
    rw [modeWord_cons, ← ih]
    rcases s with _ | s
    · have e1 : currentPart ((0, r) :: l) = (0, r) :: currentPart l := by simp [currentPart]
      have e2 : otherPart ((0, r) :: l) = otherPart l := by simp [otherPart]
      rw [e1, e2, modeWord_cons, ← prod_left]
      refine (hE.map_prod _ _ _).trans ?_
      have h1 : decoupling h h0 hnil (MultiHeisenbergVOA.J (κ := (κ : R)) (0 : Fin 1) ⊗ₜ[R]
          vac (𝕜 := R)) = a := by
        refine (decoupling_tmul h h0 hnil _ _).trans ?_
        rw [heisenbergHom_J]; exact prod_neg_one_vac _
      exact congrArg (fun x => prod (𝕜 := R) (-1 - (r : ℤ)) x _) h1
    · have e1 : currentPart ((s + 1, r) :: l) = currentPart l := by simp [currentPart]
      have e2 : otherPart ((s + 1, r) :: l) = (s, r) :: otherPart l := by simp [otherPart]
      rw [e1, e2, modeWord_cons, ← prod_right]
      refine (hE.map_prod _ _ _).trans ?_
      have h1 : decoupling h h0 hnil (vac (𝕜 := R) ⊗ₜ[R] g s) = (g s).1 :=
        decouplingHom_vac_tmul h _
      exact congrArg (fun x => prod (𝕜 := R) (-1 - (r : ℤ)) x _) h1

/-- The projection to the commutant that kills the current. -/
def comProj : V →ₗ[R] (commutantOf R a).carrier :=
  (TensorProduct.lid R _).toLinearMap ∘ₗ
    TensorProduct.map MultiHeisenbergVOA.counit LinearMap.id ∘ₗ
      (decoupling h h0 hnil).toLinearEquiv.symm.toLinearMap

theorem comProj_decoupling (x : MultiHeisenbergVOA R 1 (κ : R)) (c : (commutantOf R a).carrier) :
    comProj h h0 hnil (decoupling h h0 hnil (x ⊗ₜ c)) = MultiHeisenbergVOA.counit x • c := by
  unfold comProj
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  have h1 : (decoupling h h0 hnil).toLinearEquiv.symm.toLinearMap
      (decoupling h h0 hnil (x ⊗ₜ c)) = x ⊗ₜ c := LinearEquiv.symm_apply_apply _ _
  rw [h1, TensorProduct.map_tmul]
  exact TensorProduct.lid_tmul _ _

theorem comProj_coe (c : (commutantOf R a).carrier) : comProj h h0 hnil c.1 = c := by
  have h1 : decoupling h h0 hnil (vac (𝕜 := R) ⊗ₜ[R] c) = c.1 := decouplingHom_vac_tmul h _
  rw [← h1, comProj_decoupling, MultiHeisenbergVOA.vac_eq, MultiHeisenbergVOA.counit_vac, one_smul]

theorem counit_word (l : List (Fin 1 × ℕ)) : MultiHeisenbergVOA.counit
    (modeWord R (fun i : Fin 1 => MultiHeisenbergVOA.J (κ := (κ : R)) i) l) =
      if l = [] then 1 else 0 := by
  cases l with
  | nil => rw [modeWord_nil, MultiHeisenbergVOA.vac_eq, MultiHeisenbergVOA.counit_vac,
      ite_eq_left rfl]
  | cons p l =>
    rw [ite_eq_right (by simp), modeWord_cons, MultiHeisenbergVOA.prod_J,
      MultiHeisenbergVOA.counit_apply, MultiHeisenbergVOA.aMode_neg_val, map_mul,
      MvPolynomial.aeval_X, Pi.zero_apply, zero_mul]

/-- The projection of a word: zero if it contains `a`, and otherwise the word itself. -/
theorem comProj_word (l : List (ℕ × ℕ)) : comProj h h0 hnil (modeWord R (withCurrent a g) l) =
    if ∀ p ∈ l, p.1 ≠ 0 then modeWord R g (lowerWord l) else 0 := by
  rw [← decoupling_words h h0 hnil, comProj_decoupling, counit_word]
  by_cases hl : ∀ p ∈ l, p.1 ≠ 0
  · rw [ite_eq_left (currentPart_eq_nil.mpr hl), ite_eq_left hl, one_smul, otherPart_eq hl]
  · rw [ite_eq_right hl, ite_eq_right fun h' => hl (currentPart_eq_nil.mp h'), zero_smul]

/-- A word without the letter `a` lies in the commutant. -/
theorem derivWord_withCurrent {l : List (ℕ × ℕ)} (hl : ∀ p ∈ l, p.1 ≠ 0) :
    derivWord R (withCurrent a g) l = (derivWord R g (lowerWord l)).1 := by
  have e : derivWord R (withCurrent a g) l = derivWord R (fun s => (g s).1) (lowerWord l) := by
    induction l with
    | nil => rw [lowerWord, List.map_nil, derivWord_nil, derivWord_nil]
    | cons p l ih =>
      obtain ⟨s, r⟩ := p
      obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 :=
        ⟨s - 1, by have := hl (s, r) List.mem_cons_self; omega⟩
      have e1 : lowerWord ((s + 1, r) :: l) = (s, r) :: lowerWord l := rfl
      rw [e1, derivWord_cons, derivWord_cons, ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
      rfl
  rw [e]
  exact ((isVertexHom_of_hom (commutantOf R a).valHom).map_derivWord g _).symm

/-! ### The basis -/

variable {β : Type*} {B : Module.Basis β R V} {L : β → List (ℕ × ℕ)}
  (hB : ∀ b, B b = derivWord R (withCurrent a g) (L b))

variable (L) in
/-- The indices of the monomials without the letter `a`. -/
abbrev FreeIndex : Type _ := {b : β // ∀ p ∈ L b, p.1 ≠ 0}

/-- The word of an index. -/
def freeWord (b : FreeIndex L) : List (ℕ × ℕ) := lowerWord (L b.1)

include hB in
theorem freeWord_independent :
    LinearIndependent R fun b : FreeIndex L => derivWord R g (freeWord b) := by
  refine LinearIndependent.of_comp (commutantOf R a).carrier.subtype ?_
  have h2 : (commutantOf R a).carrier.subtype ∘ (fun b : FreeIndex L => derivWord R g (freeWord b)) =
      B ∘ Subtype.val := funext fun b => by
    change (derivWord R g (freeWord b)).1 = B b.1
    rw [hB, derivWord_withCurrent g b.2]; rfl
  rw [h2]
  exact B.linearIndependent.comp _ Subtype.val_injective

include h h0 hnil hB in
theorem freeWord_span :
    ⊤ ≤ Submodule.span R (Set.range fun b : FreeIndex L => derivWord R g (freeWord b)) := by
  have key : ∀ x ∈ Submodule.span R (Set.range B), comProj h h0 hnil x ∈
      Submodule.span R (Set.range fun b : FreeIndex L => derivWord R g (freeWord b)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [hB, derivWord_eq, map_smul, comProj_word]
      refine Submodule.smul_mem _ _ ?_
      by_cases hb : ∀ p ∈ L b, p.1 ≠ 0
      · rw [ite_eq_left hb, modeWord_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩)
      · rw [ite_eq_right hb]; exact zero_mem _
  intro c _
  have h1 := key c.1 (B.mem_span _)
  rwa [comProj_coe] at h1

/-- **The basis of the commutant**: the ordered monomials without the letter `a`. -/
def commutantBasis : Module.Basis (FreeIndex L) R (commutantOf R a).carrier :=
  Module.Basis.mk (freeWord_independent g hB) (freeWord_span h h0 hnil g hB)

theorem commutantBasis_apply (b : FreeIndex L) :
    commutantBasis h h0 hnil g hB b = derivWord R g (freeWord b) := Module.Basis.mk_apply _ _ b

theorem exists_freeWord_perm (hL : ∀ l, ∃ b, (L b).Perm l) (l : List (ℕ × ℕ)) :
    ∃ b : FreeIndex L, (freeWord b).Perm l := by
  obtain ⟨b, hb⟩ := hL (l.map fun p => (p.1 + 1, p.2))
  refine ⟨⟨b, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp (hb.mem_iff.mp hp)
    exact Nat.succ_ne_zero _
  · refine (hb.map _).trans ?_
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.Perm.of_eq (List.map_congr_left fun p _ => rfl)

end

end W1Infinity
