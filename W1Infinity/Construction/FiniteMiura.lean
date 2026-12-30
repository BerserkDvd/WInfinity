module

public import W1Infinity.Construction.FixedRank

/-!
# The finite Miura algebra at any parameter

In `L` bosons of level `α + 1`, `FiniteMiura α L` is the vertex algebra of the coefficients
of the ordered Miura operator, including the current of spin one. The parameter `α` belongs
to any commutative ℚ-algebra.

* `FiniteMiura.carrier_eq_iInf` describes the underlying submodule by conditions on adjacent
  pairs of bosons. For zero or one boson there are no conditions.
* `FiniteMiura.basis` indexes the PBW basis by multiplicities on `Fin L × ℕ`. The pair `(i,r)`
  labels the `r`-th derivative of the field of spin `i + 1`.
* `FiniteMiura.hom_ext` reduces equality of homomorphisms to equality on the `L` fields.
  Indeed the basis consists of ordered products of their derivatives.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] (α : R) (L : ℕ)

/-- The finite Miura vertex algebra of rank `L` at parameter `α`. -/
abbrev FiniteMiura := ↥(wLSubalgebra α L).carrier

namespace FiniteMiura

/-- The free-field realization in bosons of level `α + 1`. -/
def inclusion : VertexAlgHom R (FiniteMiura α L) (FreeBosons R L (α + 1)) :=
  (wLSubalgebra α L).valHom

/-- The space `W_L` is the intersection of the subspaces `A_k`, `0 ≤ k < L - 1`, which are defined by a condition on the
bosons `k` and `k + 1`. For `L = 0` and `L = 1` there is no condition, and `W_L` is the whole space. -/
theorem carrier_eq_iInf :
    (wLSubalgebra α L).carrier =
      ⨅ k : Fin (L - 1), (adjPairSubalg α L k.val (by omega)).carrier := by
  change PBWSpan α L = _
  rcases L with _ | _ | L
  · rw [PBWSpan_zero_eq_top]
    exact (top_unique (le_iInf fun k => Fin.elim0 k)).symm
  · rw [PBWSpan_one_eq_top]
    exact (top_unique (le_iInf fun k => Fin.elim0 k)).symm
  · exact PBWSpan_eq_iInf_adjPairSubalg α (by omega)

/-- The coefficient of spin `s`, extended by the vacuum at zero and by zero past rank `L`. -/
def coeff (s : ℕ) : FiniteMiura α L := by
  refine ⟨FreeBosons.miuraU α L s, ?_⟩
  change _ ∈ PBWSpan α L
  cases s with
  | zero => rw [FreeBosons.miuraU_zero_spin]; exact vac_mem_PBWSpan α L
  | succ i =>
    by_cases hi : i < L
    · have hm : inFilt L (Finsupp.single (i, 0) 1) := by
        intro p hp
        have he : p = (i, 0) := by
          by_contra hn
          exact Finsupp.mem_support_iff.mp hp (Finsupp.single_eq_of_ne hn)
        exact he.symm ▸ hi
      have h := evalMiuraPBW_mem_PBWSpan α L hm
      rw [evalMiuraPBW_single_one] at h
      exact h
    · rw [FreeBosons.miuraU_eq_zero_of_lt α L _ (by omega)]
      exact Submodule.zero_mem _

/-- The free-field image of a coefficient is the corresponding Miura field. -/
theorem inclusion_coeff (s : ℕ) :
    inclusion α L (coeff α L s) = FreeBosons.miuraU α L s := rfl

/-- The leading coefficient of the Miura operator is the vacuum. -/
@[simp] theorem coeff_zero : coeff α L 0 = vac (𝕜 := R) :=
  Subtype.ext (FreeBosons.miuraU_zero_spin α L)

/-- All fields of spin greater than the rank vanish. -/
theorem coeff_eq_zero {s : ℕ} (h : L < s) : coeff α L s = 0 :=
  Subtype.ext (FreeBosons.miuraU_eq_zero_of_lt α L s h)

/-- The identification of two kinds of labels of the basis: multiplicities of the letters `(i, r)` with `0 ≤ i < L`, and
monomials in all letters that contain only such letters. -/
def indexEquiv : ((Fin L × ℕ) →₀ ℕ) ≃ {m : WMonomial // inFilt L m} where
  toFun μ := ⟨μ.mapDomain (finNatEmbed L), by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
    exact q.1.isLt⟩
  invFun m := wMonToFin L m.val
  left_inv μ := by
    ext p
    simp [wMonToFin, Finsupp.mapDomain_apply_of_injective (finNatEmbed_injective L)]
  right_inv m := by
    apply Subtype.ext
    apply wMonToFin_injective_on_filt L _ m.property
    · ext p
      simp [wMonToFin, Finsupp.mapDomain_apply_of_injective (finNatEmbed_injective L)]
    · exact Subtype.property _

/-- The PBW basis indexed by multiplicities of derivatives of fields of spins `1,…,L`. -/
def basis : Module.Basis ((Fin L × ℕ) →₀ ℕ) R (FiniteMiura α L) :=
  (wL_pbw_basis α L).reindex (indexEquiv L).symm

/-- The basis vector for the multiplicities `μ` is the ordered product of the derivatives `Tʳ U_{i+1}` with these
multiplicities. -/
theorem basis_word (μ : (Fin L × ℕ) →₀ ℕ) :
    basis α L μ = derivWord R (fun i => coeff α L (i + 1)) (wMonList (indexEquiv L μ).val) := by
  apply Subtype.ext
  rw [basis, Module.Basis.reindex_apply, Equiv.symm_symm, wL_pbw_basis_apply]
  exact ((isVertexHom_of_hom (inclusion α L)).map_derivWord
    (fun i => coeff α L (i + 1)) (wMonList (indexEquiv L μ).val)).symm

/-- Homomorphisms out of the finite algebra are determined by the fields of spins `1,…,L`. -/
theorem hom_ext {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
    {f g : VertexAlgHom R (FiniteMiura α L) V}
    (h : ∀ i : Fin L, f (coeff α L (i.val + 1)) = g (coeff α L (i.val + 1))) : f = g := by
  have he : (fun i => f (coeff α L (i + 1))) = fun i => g (coeff α L (i + 1)) := by
    funext i
    by_cases hi : i < L
    · exact h ⟨i, hi⟩
    · rw [coeff_eq_zero α L (by omega), map_zero, map_zero]
  have hl : f.toLinearMap = g.toLinearMap := by
    apply (basis α L).ext
    intro μ
    rw [basis_word, (isVertexHom_of_hom f).map_derivWord, (isVertexHom_of_hom g).map_derivWord]
    exact congrArg (fun b => derivWord R b (wMonList (indexEquiv L μ).val)) he
  exact VertexAlgHom.ext fun x => DFunLike.congr_fun hl x

end FiniteMiura

end W1Infinity
