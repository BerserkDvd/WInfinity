module

public import W1Infinity.Yangian.Symmetric.SymmetricCopies

/-!
# The Yangian on an arbitrary module of the invariant form

On the product indexed by a scalar basis the field modes commute
with all the new scalars. This gives a module of the split vertex
algebra. The Yangian action it carries restricts to constant families.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Sym

open VertexAlgebraTools VertexModule Yangian.AffineYangian

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] [Algebra R S]
  {s p : R} {a b : S} (z : R)
  (hs : algebraMap R S s = sigma₂ a b) (hp : algebraMap R S p = sigma₃ a b)

local notation "g" => algebraMap R S
local notation "W" => W1Sym R s p z
local notation "U" => W1Inf S a b (g z)
local notation "φ" => splitMap z hs hp
local notation "sp" => Yangian.AffineYangian.specialize (g) hs hp

variable {M : Type*} [AddCommGroup M] [Module R M] [VertexModule R (W1Sym R s p z) M]

private theorem lift_modes [Module S M]
    (hc : ∀ (r : R) (v : M), r • v = g r • v)
    (hm : ∀ n (c : W) (r : S) (v : M), act (R := R) n c (r • v) = r • act (R := R) n c v) :
    ∃ _ : VertexModule S (U) M, ∀ n c (v : M), act (R := R) n c v = act (R := S) n (φ c) v := by
  let A (n : ℤ) (c : W) : Module.End S M := {
    toFun := act (R := R) n c
    map_add' := map_add _
    map_smul' := hm n c }
  let L (n : ℤ) : (U) →ₗ[S] Module.End S M :=
    (W1Inf.invBasis a b (g z)).constr S fun i => A n (basis i)
  have he (n : ℤ) (c : W) (v : M) : L n (φ c) v = act (R := R) n c v := by
    have hx : c ∈ Submodule.span R (Set.range (basis (R := R) (s₂ := s) (s₃ := p) (ψ := z))) :=
      by rw [Module.Basis.span_eq]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add _ _ _ _ ih jh => simp only [map_add, LinearMap.add_apply, ih, jh]
    | smul r x _ ih => rw [map_smulₛₗ, map_smul, LinearMap.smul_apply, ih, map_smul, LinearMap.smul_apply, hc]
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [splitMap_basis, show L n _ = A n (basis i) from Module.Basis.constr_basis _ _ _ i]
      rfl
  exact ⟨VertexModule.ofSpanning (splitMap_isVertexHom z hs hp) (span_splitMap z hs hp) hc L he,
    fun n c v => (he n c v).symm⟩

include hs hp in
private theorem from_scalar_action [Module S M]
    (hc : ∀ (r : R) (v : M), r • v = g r • v)
    (hm : ∀ n (c : W) (r : S) (v : M), act (R := R) n c (r • v) = r • act (R := R) n c v) :
    ∃ ρ : Yangian.AffineYangian s p →ₐ[R] Module.End R M, Corresponds s p z ρ := by
  obtain ⟨D, hD⟩ := lift_modes z hs hp hc hm
  let π := W1Inf.yangianAction a b (g z) M
  let ρ : Yangian.AffineYangian s p →ₐ[R] Module.End R M := {
    toFun := fun y => {
      toFun := π (sp y)
      map_add' := map_add _
      map_smul' := by intro r x; rw [RingHom.id_apply, hc, hc, map_smul] }
    map_zero' := by rw [map_zero, map_zero]; rfl
    map_one' := by rw [map_one, map_one]; rfl
    map_mul' := by intros; rw [map_mul, map_mul]; rfl
    map_add' := by intros; rw [map_add, map_add]; rfl
    commutes' := by
      intro r
      apply LinearMap.ext
      intro v
      change π (sp (algebraMap R _ r)) v = r • v
      rw [hc, specialize_scalar, AlgHom.commutes]
      rfl }
  exact ⟨ρ, corresponds_of_split z hs hp hc hD (fun _ _ => rfl)⟩

include hs hp in
private theorem from_scalar_copies {ι : Type*} [Finite ι] [Nonempty ι] (B : Module.Basis ι R S) :
    ∃ ρ : Yangian.AffineYangian s p →ₐ[R] Module.End R M, Corresponds s p z ρ := by
  let := VertexModule.pi R (W) M ι
  let := ScalarCopies.moduleOfBasis B M
  have hc (r : R) (x : ι → M) : r • x = g r • x := (ScalarCopies.algebraMap_smul B M r x).symm
  have hm (n : ℤ) (c : W) (r : S) (x : ι → M) :
      act (R := R) n c (r • x) = r • act (R := R) n c x :=
    funext (ScalarCopies.map_smul_apply B M (act (R := R) n c) r x)
  obtain ⟨π, hπ⟩ := from_scalar_action z hs hp hc hm
  exact hπ.restrict_yangian (constFamily_injective ι) (fun _ _ _ => rfl)

/-- Every weak representation of the invariant vertex algebra carries a unique compatible Yangian action. -/
theorem existsUnique_yangian :
    ∃! ρ : Yangian.AffineYangian s p →ₐ[R] Module.End R M, Corresponds s p z ρ := by
  obtain ⟨B, _, _, ι, _, _, w, x, y, h₂, h₃⟩ := scalar_basis s p
  let : Algebra ℚ B := Algebra.compHom B (algebraMap ℚ R)
  obtain ⟨ρ, hρ⟩ := from_scalar_copies (M := M) z h₂ h₃ w
  exact ⟨ρ, hρ, fun _ h => h.unique hρ⟩

end W1Infinity.W1Sym
