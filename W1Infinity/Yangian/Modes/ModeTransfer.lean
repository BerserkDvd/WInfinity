module

public import W1Infinity.Yangian.Modes.ModeCover
public import VertexAlgebraTools.Modules.Extension

/-!
# Descending the vertex identities from cyclic covers

The sum map from a product of two covers has a vertex-stable kernel.
This gives compatibility of the actions from different sources. Every
mode identity then descends along a single intertwiner at each vector.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools VertexModule Yangian.AffineYangian

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {a b z : R}

local notation "W" => W1Inf R a b z
local notation "Y" => Yangian.AffineYangian (sigma₂ a b) (sigma₃ a b)

variable {ρ : Yangian.AffineYangian (sigma₂ a b) (sigma₃ a b) →ₐ[R] Module.End R M}
  {U T : Type} [AddCommGroup U] [Module R U] [VertexModule R (W1Inf R a b z) U]
  [AddCommGroup T] [Module R T] [VertexModule R (W1Inf R a b z) T]

local notation "π" => yangianAction a b z U
local notation "τ" => yangianAction a b z T
local notation "A" => VertexModule.act (R := R) (V := W)

private theorem Intertwines.same {f : U →ₗ[R] M} {g : T →ₗ[R] M}
    (h : Intertwines z ρ f) (k : Intertwines z ρ g)
    {u : U} {v : T} (e : f u = g v) (n : ℤ) (c : W) :
    f (A n c u) = g (A n c v) := by
  let := VertexModule.product R (W) U T
  have hc := h.coprod k
  have hx : (u, -v) ∈ LinearMap.ker (f.coprod g) := by
    rw [LinearMap.mem_ker, LinearMap.coprod_apply, map_neg, e, add_neg_cancel]
  have he := LinearMap.mem_ker.mp (hc.ker n c _ hx)
  change f (A n c u) + g (A n c (-v)) = 0 at he
  rwa [map_neg, map_neg, ← sub_eq_add_neg, sub_eq_zero] at he

namespace Covered

variable (h : Covered a b z ρ)

include h in
/-- Consistency of the lifted value across all covers. -/
theorem exists_value (n : ℤ) (c : W) (x : M) :
    ∃ y : M, ∀ (S : Type) [AddCommGroup S] [Module R S] [VertexModule R (W) S]
      (f : S →ₗ[R] M), Intertwines z ρ f → ∀ u, f u = x → f (A n c u) = y := by
  obtain ⟨S, _, _, _, f, hf, u, rfl⟩ := h x
  exact ⟨f (A n c u), fun _ _ _ _ _ hg _ e => hg.same hf e n c⟩

/-- A single mode acting on one vector through a cover. -/
def value (n : ℤ) (c : W) (x : M) : M :=
  (exists_value h n c x).choose

private theorem value_map {f : U →ₗ[R] M} (hf : Intertwines z ρ f) (n : ℤ) (c : W) (u : U) :
    value h n c (f u) = f (A n c u) :=
  ((exists_value h n c (f u)).choose_spec U f hf u rfl).symm

/-- The mode as a linear endomorphism. -/
def operator (n : ℤ) (c : W) : Module.End R M where
  toFun := value h n c
  map_add' := by
    intro x y
    obtain ⟨S, _, _, _, f, hf, u, rfl⟩ := h x
    obtain ⟨S', _, _, _, g, hg, v, rfl⟩ := h y
    let := VertexModule.product R (W) S S'
    exact (value_map h (hf.coprod hg) n c (u, v)).trans (by
      change f (A n c u) + g (A n c v) = _
      rw [value_map h hf, value_map h hg])
  map_smul' := by
    intro r x
    obtain ⟨S, _, _, _, f, hf, u, rfl⟩ := h x
    rw [← map_smul f, value_map h hf, value_map h hf, map_smul, map_smul, RingHom.id_apply]

/-- Descended action, linear in both arguments. -/
def modes (n : ℤ) : (W) →ₗ[R] Module.End R M where
  toFun := operator h n
  map_add' := by
    intro c d
    apply LinearMap.ext
    intro x
    obtain ⟨S, _, _, _, f, hf, u, rfl⟩ := h x
    change value h n (c+d) (f u) = value h n c (f u) + value h n d (f u)
    rw [value_map h hf, value_map h hf, value_map h hf, map_add, LinearMap.add_apply, map_add]
  map_smul' := by
    intro r c
    apply LinearMap.ext
    intro x
    obtain ⟨S, _, _, _, f, hf, u, rfl⟩ := h x
    change value h n (r • c) (f u) = r • value h n c (f u)
    rw [value_map h hf, value_map h hf, map_smul, LinearMap.smul_apply, map_smul]

/-- Every covering map respects the descended modes. -/
theorem modes_map {f : U →ₗ[R] M} (hf : Intertwines z ρ f) (n : ℤ) (c : W) (u : U) :
    modes h n c (f u) = f (A n c u) := value_map h hf n c u

/-- Vertex action defined by the Yangian-linear covers. -/
@[reducible] def vertex : VertexModule R (W) M :=
  VertexModule.ofCover (modes h) (by
    intro x
    obtain ⟨S, _, _, _, f, hf, u, rfl⟩ := h x
    exact ⟨S, inferInstance, inferInstance, inferInstance, f, u, rfl, modes_map h hf⟩)

/-- The Yangian action of the descended vertex module equals the specified action. -/
theorem action : letI := h.vertex; yangianAction a b z M = ρ := by
  let := h.vertex
  apply AlgHom.ext
  intro y
  apply LinearMap.ext
  intro x
  obtain ⟨S, _, _, _, f, hf, u, rfl⟩ := h x
  have hm : IsHom R (W) f := fun n c v => (modes_map h hf n c v).symm
  exact (FullyFaithful.map_yangianAction hm y u).symm.trans (hf y u)

end Covered

end W1Infinity.W1Inf
