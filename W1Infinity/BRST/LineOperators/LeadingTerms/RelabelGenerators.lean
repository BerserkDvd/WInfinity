module

public import W1Infinity.BRST.LeadingPart
public import W1Infinity.BRST.LineOperators.Relabel.Reindexing
public import W1Infinity.BRST.SymbolsRank

/-!
# The Jacobi identity and ranks for lists with other names for the generators

Let `D` and `D'` be lists of linear operator products that are the same up to the names of the generators: there is a
bijection `e : G' ≃ G` of the generators that respects all coefficients (`IsReindexing D' D e`, see `Reindexing`). Then
the vertex superalgebras `Voa D'` and `Voa D` are isomorphic. This file contains the properties of the two lists that
are needed for the theorems on leading terms.

* `IsReindexing.isLie`: if `D` satisfies skew-symmetry and the Jacobi identity, then so does `D'`.
* `IsReindexing.isRank`: ranks `r(a)` for `D` define ranks `r(e(a))` for `D'`.
* `IsReindexing.blocks`: a division of the generators of `D` into blocks (`LeadingPart`) defines a division of the
  generators of `D'` into blocks.
* `IsReindexing.hom_mem_rankLT_iff`: the isomorphism `Voa D' → Voa D` preserves the rank of the vectors.
* `relabel e D`: for a list `D` and a bijection `e : G' ≃ G` the list with the generators `a ∈ G'` and with the operator
  products of the generators `e(a)`. It is the same as `D` up to the names of the generators (`isReindexing_relabel`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LinearOPE

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra

variable {R G G' : Type*} [CommRing R]

/-! ### Properties of lists that do not depend on the names of the generators -/

namespace IsReindexing

variable {D' : LinearOPE R G'} {D : LinearOPE R G} {e : G' ≃ G} (h : IsReindexing D' D e)
include h

/-- The generators in the simple pole of `a` and `b` in the list `D'` correspond to the generators in the simple pole of
`e(a)` and `e(b)` in the list `D`. -/
theorem mem_support {a b c : G'} (hc : c ∈ (D'.lin a b).support) : e c ∈ (D.lin (e a) (e b)).support := by
  rw [Finsupp.mem_support_iff] at hc ⊢
  rwa [← h.lin]

/-- A combination of vectors with the coefficients of a bracket. -/
private theorem linComb_lin {M : Type*} [AddCommGroup M] [Module R M] (v : G → M) (a b : G') :
    Finsupp.linearCombination R (fun x => v (e x)) (D'.lin a b) =
      Finsupp.linearCombination R v (D.lin (e a) (e b)) := by
  rw [← h.lin_mapDomain, Finsupp.linearCombination_mapDomain]; rfl

/-- **Skew-symmetry and the Jacobi identity** do not depend on the names of the generators. -/
theorem isLie (hD : IsLie D) : IsLie D' := by
  have hinj := Finsupp.mapDomain_injective (M := R) e.injective
  have hsg : ∀ a b, D'.sg a b = D.sg (e a) (e b) := fun a b => by rw [sg, sg, h.par, h.par]
  have h2 : ∀ a b c, (Finsupp.linearCombination R (fun x => D'.lin x c) (D'.lin a b)).mapDomain e =
      Finsupp.linearCombination R (fun x => D.lin x (e c)) (D.lin (e a) (e b)) := fun a b c => by
    rw [← h.linComb_lin fun x => D.lin x (e c)]
    refine (map_linComb (Finsupp.lmapDomain R R e) _ _).trans ?_
    exact congrArg (fun v => Finsupp.linearCombination R v _) (funext fun x => h.lin_mapDomain x c)
  refine ⟨fun a b => hinj ?_, fun a b => ?_, fun a b => ?_, fun a b c => hinj ?_, fun a b c => ?_, fun a b c => ?_⟩
  · rw [Finsupp.mapDomain_smul, h.lin_mapDomain, h.lin_mapDomain, hsg, hD.lin_skew]
  · rw [h.simple, h.simple, hsg, hD.simple_skew]
  · rw [h.double, h.double, hsg, hD.double_symm]
  · rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, h2, h2, h2, hsg, hsg, hsg, hD.lin_jacobi]
  · simp only [h.simple, h.linComb_lin fun x => D.simple x (e c), h.linComb_lin fun x => D.simple x (e a),
      h.linComb_lin fun x => D.simple x (e b), hsg]
    exact hD.simple_jacobi _ _ _
  · simp only [h.double, h.linComb_lin fun x => D.double x (e c), h.linComb_lin fun x => D.double x (e a), hsg]
    exact hD.double_inv _ _ _

/-- **Ranks** `r(a)` of the generators of `D` define ranks `r(e(a))` of the generators of `D'`. -/
theorem isRank {r : G → ℕ} (hr : IsRank D r) : IsRank D' fun a => r (e a) :=
  ⟨fun a b _ hc => hr.lin (e a) (e b) _ (h.mem_support hc), fun a b h1 => hr.const (e a) (e b) (by
    rwa [h.simple, h.double] at h1)⟩

/-- **Blocks** of the generators of `D` (`Blocks`) define blocks of the generators of `D'`: the generator `a` belongs to
the block of the generator `e(a)`. -/
theorem blocks {kind : G → ℕ} (hB : Blocks D (commOPE R D.par) kind id) :
    Blocks D' (commOPE R D'.par) (fun a => kind (e a)) id where
  bracket a b ha c hc := hB.bracket _ _ ha _ (h.mem_support hc)
  abelian a b hab ha := Finsupp.mapDomain_injective e.injective (by
    rw [h.lin_mapDomain, hB.abelian _ _ hab ha, Finsupp.mapDomain_zero])
  free _ _ := rfl
  par _ _ := rfl
  neg _ h _ := h
  inj := Function.injective_id.injOn

variable [Algebra ℚ R]

/-- The isomorphism `Voa D' → Voa D` does not raise the rank. -/
private theorem hom_mem_rankLT {r : G → ℕ} {k : ℕ} {v : D'.Voa} (hv : v ∈ rankLT D' (fun a => r (e a)) k) :
    h.hom v ∈ rankLT D r k := by
  refine (Submodule.span_le (p := (rankLT D r k).comap h.hom.toLinearMap)).mpr ?_ hv
  rintro _ ⟨l, hl, hr, rfl⟩
  change h.hom (Voa.word D' l) ∈ rankLT D r k
  rw [Voa.hom_word h.hom_gen]
  refine word_mem_rankLT (fun x hx => ?_) (lt_of_eq_of_lt ?_ hr)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hl y hy
  · rw [wordRank, wordRank, List.map_map]; rfl

/-- **The isomorphism `Voa D' → Voa D` preserves the rank**: the rank of the image of a vector is smaller than `k` if
and only if the rank of the vector is smaller than `k`. -/
theorem hom_mem_rankLT_iff {r : G → ℕ} {k : ℕ} {v : D'.Voa} :
    h.hom v ∈ rankLT D r k ↔ v ∈ rankLT D' (fun a => r (e a)) k := by
  refine ⟨fun hv => ?_, h.hom_mem_rankLT⟩
  have h1 := h.symm.hom_mem_rankLT (r := fun a => r (e a)) (k := k) (v := h.hom v) (by simpa using hv)
  rwa [h.symm_hom_hom] at h1

end IsReindexing

/-! ### The list with other names for the generators -/

variable (e : G' ≃ G) (D : LinearOPE R G)

/-- **Other names for the generators**: the operator products of the generators `e(a)`, `a ∈ G'`, of the list `D` as a
list with the index set `G'`. -/
def relabel : LinearOPE R G' where
  par a := D.par (e a)
  lin a b := (D.lin (e a) (e b)).mapDomain e.symm
  simple a b := D.simple (e a) (e b)
  double a b := D.double (e a) (e b)
  lin_par a b c hc := D.lin_par _ _ _ (by
    classical
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
    rwa [e.apply_symm_apply])
  simple_par a b := D.simple_par _ _
  double_par a b := D.double_par _ _

/-- The list `relabel e D` is the same as `D` up to the names of the generators. -/
theorem isReindexing_relabel : IsReindexing (relabel e D) D e where
  par _ := rfl
  lin a b c := by
    change (D.lin (e a) (e b)).mapDomain e.symm c = _
    rw [Finsupp.mapDomain_equiv_apply, e.symm_symm]
  simple _ _ := rfl
  double _ _ := rfl

end W1Infinity.BRST.LinearOPE
