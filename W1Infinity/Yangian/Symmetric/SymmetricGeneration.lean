module

public import W1Infinity.Yangian.Symmetric.SymmetricSpecialization
import W1Infinity.ParameterRoots
import VertexAlgebraTools.Algebra.SpanDescent

/-!
# Generation of the symmetric form by its first three fields

Extend the submodule to a free splitting ring and use generation
there. The extended inclusion is surjective, hence so is the
original one.
-/

@[expose] public section

namespace W1Infinity.W1Sym

open VertexAlgebraTools VertexSuperAlgebra

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] [Algebra R S]
  {s p z : R}

local notation "V" => W1Sym R s p z
local notation "g" => algebraMap R S
local notation "F" => extendState (S := S) s p z

private theorem split_generation (a b : R)
    (A : Submodule R (W1Sym R (sigma₂ a b) (sigma₃ a b) z))
    (hv : vac (𝕜 := R) ∈ A)
    (hp : ∀ n : ℤ, ∀ x ∈ A, ∀ y ∈ A, prod (𝕜 := R) n x y ∈ A)
    (hl : ∀ i, low (sigma₂ a b) (sigma₃ a b) z i ∈ A) : A = ⊤ := by
  let e := toW1Linear a b z
  have he : IsVertexHom e.toLinearMap := toW1Linear_isVertexHom a b z
  have h (i) : W1Inf.lowSpin a b z i ∈ A.map e.toLinearMap :=
    ⟨_, hl i, toW1Linear_low z a b i⟩
  have ht : A.map e.toLinearMap = ⊤ := by
    refine W1Inf.eq_top_of_mem ⟨_, hv, he.map_vac⟩ ?_ (h 0) (h 1) (h 2)
    rintro n _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, hp n x hx y hy, he.map_prod n x y⟩
  apply top_unique
  intro x _
  have hx : e x ∈ A.map e.toLinearMap := ht ▸ Submodule.mem_top
  obtain ⟨y, hy, hxy⟩ := hx
  rwa [← e.injective hxy]

variable (A : Submodule R (W1Sym R s p z)) (hv : vac (𝕜 := R) ∈ A)
  (hp : ∀ n : ℤ, ∀ x ∈ A, ∀ y ∈ A, prod (𝕜 := R) n x y ∈ A)
  (hl : ∀ i, low s p z i ∈ A)

include hv hp hl

private theorem descend [Module.FaithfullyFlat R S] (a b : S)
    (h₂ : g s = sigma₂ a b) (h₃ : g p = sigma₃ a b) : A = ⊤ := by
  let B := Submodule.span S ((F) '' (A : Set (V)))
  have hF := extendState_isVertexHom (S := S) s p z
  have hB (x : V) (hx : x ∈ A) : F x ∈ B := Submodule.subset_span ⟨_, hx, rfl⟩
  have h₀ : vac (𝕜 := S) ∈ B := hF.map_vac ▸ hB _ hv
  have h₁ (i) : low (g s) (g p) (g z) i ∈ B := extendState_low (S := S) s p z i ▸ hB _ (hl i)
  have hm : ∀ n : ℤ, ∀ x ∈ B, ∀ y ∈ B, prod (𝕜 := S) n x y ∈ B := by
    intro n x hx y hy
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
    | add _ _ _ _ h k => rw [map_add, LinearMap.add_apply]; exact add_mem h k
    | smul r _ _ h => rw [map_smul, LinearMap.smul_apply]; exact B.smul_mem r h
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
      | smul r _ _ h => rw [map_smul]; exact B.smul_mem r h
      | mem y hy =>
        obtain ⟨v, hv', rfl⟩ := hy
        rw [← hF.map_prod]
        exact hB _ (hp _ _ hu _ hv')
  have ht : B = ⊤ := by
    have h : ∀ (t q : S), t = sigma₂ a b → q = sigma₃ a b →
        ∀ D : Submodule S (W1Sym S t q (g z)), vac (𝕜 := S) ∈ D →
        (∀ n : ℤ, ∀ x ∈ D, ∀ y ∈ D, prod (𝕜 := S) n x y ∈ D) →
        (∀ i, low t q (g z) i ∈ D) → D = ⊤ := by
      rintro _ _ rfl rfl
      exact split_generation a b
    exact h _ _ h₂ h₃ B h₀ hm h₁
  exact eq_top_of_span_extension (extend (S := S) s p z) A ht

/-- The three invariant fields generate the vertex algebra without any choice of roots. -/
theorem eq_top_of_low : A = ⊤ := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    have := Module.subsingleton R (V)
    exact Subsingleton.elim _ _
  | inr h =>
    obtain ⟨S, _, _, _, _, a, b, h₂, h₃⟩ := exists_free_parameter_roots s p
    let : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ R)
    exact descend A hv hp hl a b h₂ h₃

end W1Infinity.W1Sym
