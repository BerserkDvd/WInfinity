module

public import VertexAlgebraTools.Modules.ShiftByCurrent
public import VertexAlgebraTools.Modules.TensorProducts
public import VertexAlgebraTools.Modules.Submodules

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-!
# The annihilator of a module, and modules of a quotient

Let `M` be a module over the even vertex algebra `V`. The annihilator of `M` is the space of all `a ∈ V` such that all
operators `a₍ₙ₎` are zero on `M` (`VertexModule.annihilator`).

* With `x` it contains all products `a₍ₙ₎x` (`prod_mem_annihilator`). If `M ≠ 0`, it does not contain the vacuum
  (`vac_notMem_annihilator`).
* The annihilator of `M` is contained in the annihilators of the submodules and of the quotients of `M`
  (`annihilator_le_of_injective`, `annihilator_le_of_surjective`) and in the annihilator of the module shifted by a
  current (`annihilator_le_shift`).
* Let the base ring be a field, and let `φ`, `φ'` be linear maps, defined on `V` and on `W`, whose kernels are contained
  in the annihilators of the modules `M` and `N`. Then the kernel of `φ ⊗ φ'` is contained in the annihilator of the
  module `M ⊗ N` over `V ⊗ W` (`ker_map_le_annihilator`).

Let `φ : V → W` be a surjective homomorphism of vertex algebras. The modules over `W` are the modules over `V` whose
annihilator contains the kernel of `φ`:

* The restriction of a module over `W` along `φ` has this property (`ker_le_annihilator_comap`). It has the same
  submodules and the same homomorphisms as the module over `W` (`isSubmodule_comap_iff`, `isHom_comap_iff`). So it is
  irreducible if and only if the module over `W` is irreducible (`isIrreducible_comap_iff`).
* Every module over `V` with this property is the restriction of a module over `W` (`descend`, `comap_descend`). If it
  is irreducible over `V`, then it is irreducible over `W` (`isIrreducible_descend`).

*Source.* That the annihilator is an ideal is Proposition 4.5.11 of Lepowsky and Li, *Introduction to Vertex Operator
Algebras and Their Representations*, Progress in Math. 227, Birkhäuser, 2004. For twisted modules see Li and Yamskulna,
arXiv:math/0503272v1, Proposition 3.4.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.VertexModule

open VertexSuperAlgebra
open scoped TensorProduct

/-! ### The annihilator -/

section Annihilator

variable {R V M M' : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup M] [Module R M] [VertexModule R V M] [AddCommGroup M'] [Module R M'] [VertexModule R V M']

variable (R V M) in
/-- **The annihilator of the module `M`**: the space of all `a ∈ V` with `a₍ₙ₎ = 0` on `M` for all `n`. -/
def annihilator : Submodule R V := ⨅ n : ℤ, LinearMap.ker (act (R := R) (M := M) n)

/-- The elements of the annihilator are the `a` with `a₍ₙ₎ = 0` on `M` for all `n`. -/
theorem mem_annihilator {a : V} : a ∈ annihilator R V M ↔ ∀ n : ℤ, act (R := R) (M := M) n a = 0 := by
  simp [annihilator, Submodule.mem_iInf]

/-- If `x` belongs to the annihilator, then all products `a₍ₙ₎x` belong to it. -/
theorem prod_mem_annihilator (n : ℤ) (a : V) {x : V} (hx : x ∈ annihilator R V M) :
    prod (𝕜 := R) n a x ∈ annihilator R V M := by
  rw [mem_annihilator] at hx ⊢
  refine fun k => LinearMap.ext fun v => ?_
  rw [iterate_formula]
  exact finiteSum_eq_zero fun j => by simp [hx]

/-- The annihilator of a module `M ≠ 0` does not contain the vacuum. -/
theorem vac_notMem_annihilator [Nontrivial M] : vac (𝕜 := R) ∉ annihilator R V M := fun h => by
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  refine hv ?_
  rw [← vac_neg_one (R := R) (V := V) v, mem_annihilator.mp h, LinearMap.zero_apply]

/-- The annihilator of `M` is contained in the annihilator of every submodule of `M`. -/
theorem annihilator_le_of_injective {f : M' →ₗ[R] M} (hf : IsHom R V f) (h : Function.Injective f) :
    annihilator R V M ≤ annihilator R V M' := fun a ha => mem_annihilator.mpr fun n => LinearMap.ext fun v => h (by
  rw [hf, mem_annihilator.mp ha, LinearMap.zero_apply, LinearMap.zero_apply, map_zero])

/-- The annihilator of `M` is contained in the annihilator of every quotient of `M`. -/
theorem annihilator_le_of_surjective {f : M →ₗ[R] M'} (hf : IsHom R V f) (h : Function.Surjective f) :
    annihilator R V M ≤ annihilator R V M' := fun a ha => mem_annihilator.mpr fun n => LinearMap.ext fun v => by
  obtain ⟨v, rfl⟩ := h v
  rw [← hf, mem_annihilator.mp ha, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-! ### Shifted modules -/

section Shift

variable {h : V} {κ : R} (hh : IsCurrent (R := R) h κ) (h0 : ∀ x : V, prod (𝕜 := R) 0 h x = 0)

include hh h0

/-- Let `I` be a subspace that contains with `x` all products `h₍ₙ₎x`. Then `I` is stable under the coefficients `Δ_k`
of `Δ(z) = exp(∑_{n ≥ 1} ((-1)^{n+1}/n) h₍ₙ₎ z⁻ⁿ)`. -/
theorem shiftCoeff_mem {I : Submodule R V} (hI : ∀ n : ℤ, ∀ x ∈ I, prod (𝕜 := R) n h x ∈ I) (k : ℕ) :
    ∀ x ∈ I, shiftCoeff (R := R) h k x ∈ I := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx
    rcases k with _ | k
    · rwa [ModuleShift.shiftCoeff_zero]
    · -- the recursion for `(k+1) Δ_{k+1} x`
      refine mem_of_natCast_smul_mem (n := k + 1) (Nat.succ_ne_zero k) ?_
      rw [ModuleShift.smul_shiftCoeff hh h0 (k + 1) x]
      refine I.sum_mem fun y hy => I.smul_mem _ ?_
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
      rcases Nat.eq_zero_or_pos y.1 with h2 | h2
      · rw [h2, Nat.cast_zero, h0, map_zero]
        exact I.zero_mem
      · exact ih y.2 (by omega) _ (hI _ _ hx)

/-- The annihilator of `M` is contained in the annihilator of the module shifted by the current `h`. -/
theorem annihilator_le_shift (hnil : ∀ x : V, ∃ N, IsKilledByModes R h N x) :
    annihilator R V M ≤ letI := shift (M := M) hh h0 hnil; annihilator R V M := fun a ha => by
  have h1 := fun k => mem_annihilator.mp
    (shiftCoeff_mem hh h0 (fun n x hx => prod_mem_annihilator (M := M) n h hx) k a ha)
  let := shift (M := M) hh h0 hnil
  exact mem_annihilator.mpr fun n => LinearMap.ext fun v => finiteSum_eq_zero fun k => LinearMap.congr_fun (h1 k _) v

end Shift

end Annihilator

/-! ### Tensor products -/

/-- If the kernels of `φ : V → A` and `φ' : W → B` are contained in the annihilators of `M` and `N`, then the kernel of
`φ ⊗ φ'` is contained in the annihilator of the module `M ⊗ N` over `V ⊗ W`. -/
theorem ker_map_le_annihilator {K V W M N A B : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
    [VertexAlgebra K V] [AddCommGroup W] [Module K W] [VertexAlgebra K W] [AddCommGroup M] [Module K M]
    [VertexModule K V M] [AddCommGroup N] [Module K N] [VertexModule K W N] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {φ : V →ₗ[K] A} {φ' : W →ₗ[K] B} (hM : LinearMap.ker φ ≤ annihilator K V M)
    (hN : LinearMap.ker φ' ≤ annihilator K W N) : LinearMap.ker (TensorProduct.map φ φ') ≤
      letI : VertexModule K (V ⊗[K] W) (M ⊗[K] N) := tensor
      annihilator K (V ⊗[K] W) (M ⊗[K] N) := by
  let : VertexModule K (V ⊗[K] W) (M ⊗[K] N) := tensor
  -- a pure tensor acts by zero if one of its factors does
  have key : ∀ (a : V) (b : W), a ∈ annihilator K V M ∨ b ∈ annihilator K W N →
      a ⊗ₜ[K] b ∈ annihilator K (V ⊗[K] W) (M ⊗[K] N) := fun a b hab => mem_annihilator.mpr fun n =>
    LinearMap.ext fun v => finsum_eq_zero_of_forall_eq_zero fun i => by
      rcases hab with ha | hb
      · rw [mem_annihilator.mp ha, TensorProduct.map_zero_left, LinearMap.zero_apply]
      · rw [mem_annihilator.mp hb, TensorProduct.map_zero_right, LinearMap.zero_apply]
  -- the kernel of `φ ⊗ φ'` is spanned by the pure tensors with a factor in the kernel of `φ` or of `φ'`
  have hφ : TensorProduct.map φ φ' = TensorProduct.map ((LinearMap.ker φ).liftQ φ le_rfl)
      ((LinearMap.ker φ').liftQ φ' le_rfl) ∘ₗ TensorProduct.map (LinearMap.ker φ).mkQ (LinearMap.ker φ').mkQ := by
    rw [← TensorProduct.map_comp, Submodule.liftQ_mkQ, Submodule.liftQ_mkQ]
  rw [hφ, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr (TensorProduct.map_injective_of_flat_flat _ _
      (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
      (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)))),
    TensorProduct.map_ker (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _), sup_le_iff]
  -- first the tensors `a ⊗ b` with `b` in the kernel of `φ'`, then those with `a` in the kernel of `φ`
  constructor <;> rintro _ ⟨x, rfl⟩ <;> induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | tmul a b => first | exact key a b (.inr (hN b.2)) | exact key a b (.inl (hM a.2))

/-! ### Modules of a quotient -/

section Quotient

variable {R V W M M' : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexAlgebra R W] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  (φ : VertexAlgHom R V W)

section Restriction

variable [VertexModule R W M] [VertexModule R W M']

/-- The kernel of `φ` annihilates the restriction along `φ` of every module over `W`. -/
theorem ker_le_annihilator_comap :
    LinearMap.ker φ.toLinearMap ≤ letI := comap (M := M) φ; annihilator R V M := fun a ha => by
  let := comap (M := M) φ
  exact mem_annihilator.mpr fun n => (congrArg (act (R := R) (M := M) n) (LinearMap.mem_ker.mp ha)).trans (map_zero _)

variable (hφ : Function.Surjective φ)

include hφ

/-- A subspace is a submodule of the restriction of `M` along `φ` if and only if it is a submodule of `M`. -/
theorem isSubmodule_comap_iff {N : Submodule R M} :
    (letI := comap (M := M) φ; IsSubmodule R V N) ↔ IsSubmodule R W N := by
  refine ⟨fun h n b x hx => ?_, fun h n a => h n (φ a)⟩
  obtain ⟨a, rfl⟩ := hφ b
  exact h n a x hx

/-- A linear map is a homomorphism of the restrictions along `φ` if and only if it is a homomorphism of modules over
`W`. -/
theorem isHom_comap_iff {f : M →ₗ[R] M'} :
    (letI := comap (M := M) φ; letI := comap (M := M') φ; IsHom R V f) ↔ IsHom R W f := by
  refine ⟨fun h n b x => ?_, fun h n a => h n (φ a)⟩
  obtain ⟨a, rfl⟩ := hφ b
  exact h n a x

/-- The restriction of `M` along `φ` is irreducible if and only if `M` is irreducible. -/
theorem isIrreducible_comap_iff : (letI := comap (M := M) φ; IsIrreducible R V M) ↔ IsIrreducible R W M := by
  let := comap (M := M) φ
  exact ⟨fun h => ⟨h.nontrivial, fun N hN => h.eq_bot_or_eq_top N ((isSubmodule_comap_iff φ hφ).mpr hN)⟩,
    fun h => ⟨h.nontrivial, fun N hN => h.eq_bot_or_eq_top N ((isSubmodule_comap_iff φ hφ).mp hN)⟩⟩

end Restriction

variable [VertexModule R V M] (hφ : Function.Surjective φ)
  (h : LinearMap.ker φ.toLinearMap ≤ annihilator R V M)

/-- The operators `φ(a)₍ₙ₎ = a₍ₙ₎` of the module `descend φ hφ h`. -/
def descendAct (n : ℤ) : W →ₗ[R] Module.End R M :=
  φ.toLinearMap.liftOfSurjective hφ ⟨act (R := R) n, fun _ ha => mem_annihilator.mp (h ha) n⟩

/-- The operators satisfy `φ(a)₍ₙ₎ = a₍ₙ₎`. -/
theorem descendAct_apply (n : ℤ) (a : V) : descendAct φ hφ h n (φ a) = act (R := R) n a :=
  φ.toLinearMap.equivOfSurjective_apply hφ fun _ ha => mem_annihilator.mp (h ha) n

/-- **Modules of a quotient.** Let `φ : V → W` be a surjective homomorphism whose kernel is contained in the
annihilator of the module `M`. Then `M` is a module over `W`, and `φ(a)₍ₙ₎` acts as `a₍ₙ₎`. -/
@[reducible] def descend : VertexModule R W M where
  act := descendAct φ hφ h
  truncation x v := by
    obtain ⟨a, rfl⟩ := hφ x
    simpa only [descendAct_apply] using truncation (R := R) a v
  vac_neg_one v := by rw [← φ.map_vac, descendAct_apply, vac_neg_one]
  vac_ne n v hn := by rw [← φ.map_vac, descendAct_apply, vac_ne n v hn]
  borcherds x y v m n k := by
    obtain ⟨a, rfl⟩ := hφ x
    obtain ⟨b, rfl⟩ := hφ y
    simpa only [← φ.map_prod, descendAct_apply] using borcherds (R := R) a b v m n k

/-- The restriction of the module `descend φ hφ h` along `φ` is the given module. -/
theorem comap_descend : (letI := descend φ hφ h; comap φ) = ‹VertexModule R V M› := by
  -- a module structure is determined by the operators `a₍ₙ₎`
  have key : ∀ m m' : VertexModule R V M, m.act = m'.act → m = m' := by
    rintro ⟨⟩ ⟨⟩ rfl
    rfl
  exact key _ _ (funext fun n => LinearMap.ext (descendAct_apply φ hφ h n))

/-- If `M` is irreducible as a module over `V`, then it is irreducible as a module over the quotient. -/
theorem isIrreducible_descend (hM : IsIrreducible R V M) : letI := descend φ hφ h; IsIrreducible R W M := by
  let := descend φ hφ h
  rw [← isIrreducible_comap_iff φ hφ, comap_descend]
  exact hM

end Quotient

end VertexAlgebraTools.VertexModule
