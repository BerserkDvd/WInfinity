module

public import W1Infinity.BRST.LineOperators.OddElement.OddDifferential

import W1Infinity.BRST.LineOperators.OddElement.OddFields

/-!
# The reduction of the line spaces by an odd nilpotent element

Let `n ≥ 1`, let `I` be a finite set of indices with parities `p`, and let `WithPairs I T` be the set `I` with
additional pairs `(i_t, o_t)`, `t ∈ T`, of an even index and an odd index. If `p` belongs to `𝔤𝔩(M|L)` and `T` has `k`
elements, then the larger set belongs to `𝔤𝔩(M+k|L+k)`. Let `ρ` be a representation of `𝔤𝔩(M+k+n|L+k)` and `σ` a
representation of `𝔤𝔩(M+k|L+k)`, with finite weight bases. All weights of `ρ` and `σ` have to be at most zero. This
holds for the representations of contravariant type. Let `ρ₋` and `σ₋` be the representations of `𝔤𝔩(M+n|L)` and
`𝔤𝔩(M|L)` on the vectors whose weights are zero for all additional indices (`hookZeroPart`, `innerZeroPart`).

The elements of the line space `hookLine q Ψ ρ σ` are the homomorphisms `Φ` from `σ` to the closed vectors of the Weyl
module of `ρ`. Such a homomorphism is given by the vectors `Φ_s` for the basis vectors `s` of `σ`. Let `D` be the zero
mode of the odd current `∑_t Ê_{i_t o_t}`. A vector `x` *reduces* to a vector `u` of the algebra for the index set `I`
if `x = u + Dy` for some `y` (`ReducesModExact`), where the algebra for `I` is regarded as a subalgebra of the algebra
for the larger index set.

* `oddHomReduction`: the map `Φ ↦ F(Φ)` between spaces of homomorphisms, for arbitrary subspaces `N` and `N₀` in the
  place of the spaces of closed vectors, such that the elements of `N` reduce to elements of `N₀`.
* `oddReduction hρ hσ`: **the linear map** `F` from `hookLine q Ψ ρ σ` to `hookLine q Ψ ρ₋ σ₋`. For a basis vector `s`
  of `σ₋` the vector `F(Φ)_s` is the only vector to which `Φ_s` reduces (`reduces_oddReduction`,
  `oddReduction_apply_eq_iff`). So it is the class of `Φ_s` in the cohomology of `D`.
* `isHom_oddReduction`: **the map `F` is a homomorphism of modules** over every even vertex algebra `C` that maps to the
  two cosets by homomorphisms `f` and `f₀` such that `f(c)` reduces to `f₀(c)` for all `c`.
* `isHom_oddReduction_of_hookField`: **the map `F` is linear over `W_{1+∞}`**, which acts by homomorphisms to the two
  cosets that map `J`, `T`, `V` to the explicit fields `hookField`.
* `hookZeroPart_isContravariant`, `innerZeroPart_isContravariant`: **if `ρ` and `σ` are of the contravariant types `l`
  and `m`, and if these diagrams belong to the hooks for the smaller set of indices, then `ρ₋` and `σ₋` are of the
  contravariant types `l` and `m`.**

All statements hold for every number `Ψ`. Compare the functor `ker x / im x` of Duflo and Serganova, arXiv:math/0507198.

*Proof.* The zero modes of the currents act on the vectors `Φ_s` by the representation `σ`. The matrix units
`E_{i_t o_t}` annihilate the basis vectors of `σ` with weight zero for all additional indices, because all weights are
at most zero. So `DΦ_s = 0`. The reduction of the closed vectors of `D` is compatible with all products, it maps the
currents of `𝔤𝔩(M|L)` to the currents of `𝔤𝔩(M|L)`, and it maps the closed vectors of the Weyl module of `ρ` to closed
vectors of the Weyl module of `ρ₋` (`mem_closedWeyl_of_reduces`). The elements `c` of `W_{1+∞}` for which the image in
the first coset reduces to the image in the second coset form a vertex subalgebra. It contains `J`, `T`, `V`
(`reduces_hookField`), so it contains all elements.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I T : Type*} [Fintype I] [Fintype T] {n : ℕ} {p : I → Parity}

/-! ### Numbers of indices -/

section Counts

omit [Algebra ℚ K]

/-- The number of the even indices of the larger set. -/
theorem evenCount_pairsParity (p : I → Parity) :
    evenCount (pairsParity (T := T) p) = evenCount p + Fintype.card T := by
  rw [pairsParity, evenCount_sum, evenCount_sum]
  congr 1
  simp [evenCount]

/-- The number of the odd indices of the larger set. -/
theorem oddCount_pairsParity (p : I → Parity) : oddCount (pairsParity (T := T) p) = oddCount p + Fintype.card T := by
  rw [pairsParity, oddCount_sum, oddCount_sum]
  congr 1
  simp [oddCount]

end Counts

variable [DecidableEq I] [DecidableEq T] (q : Fin n) (Ψ : K) {J J' : Type*}

/-! ### The zero parts of the representations -/

section ZeroParts

omit [Algebra ℚ K] [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]

/-- **The zero part of a representation of `𝔤𝔩(M+k|L+k)`**: the representation of `𝔤𝔩(M|L)` on the vectors whose weights
are zero for all additional indices. -/
abbrev innerZeroPart (σ : GlRep K (pairsParity (T := T) p) J') :
    GlRep K p {j // σ.IsZeroAt (Equiv.refl (WithPairs I T)) j} := σ.zeroPart (Equiv.refl _) (pairsParity_inl p)

end ZeroParts

/-- **The zero part of a representation of contravariant type `l` of `𝔤𝔩(M+k+n|L+k)`** is of contravariant type `l`, if
the diagram `l` belongs to the hook of `𝔤𝔩(M+n|L)`. -/
theorem hookZeroPart_isContravariant {ρ : GlRep K (rowParity (n := n) (pairsParity (T := T) p)) J} {l : YoungDiagram}
    (h : ρ.IsContravariant l) (hl : InHook (rowParity (n := n) p) l) : (hookZeroPart ρ).IsContravariant l :=
  h.zeroPart _ hl

/-- **The zero part of a representation of contravariant type `m` of `𝔤𝔩(M+k|L+k)`** is of contravariant type `m`, if
the diagram `m` belongs to the hook of `𝔤𝔩(M|L)`. -/
theorem innerZeroPart_isContravariant {σ : GlRep K (pairsParity (T := T) p) J'} {m : YoungDiagram}
    (h : σ.IsContravariant m) (hm : InHook p m) : (innerZeroPart σ).IsContravariant m :=
  h.zeroPart _ hm

/-! ### The reduction of the homomorphisms -/

section Reduction

variable {ρ : GlRep K (rowParity (n := n) (pairsParity (T := T) p)) J} {σ : GlRep K (pairsParity (T := T) p) J'}

/-- The homomorphisms from the algebras without letters are compatible with the inclusions. -/
private theorem negIncl_hom (u : NegAlgebra p q Ψ) : negIncl q Ψ ρ ((negOPE_isSublist (T := T) p q Ψ).hom u) =
    negExtIncl q Ψ ρ (negIncl q Ψ (hookZeroPart ρ) u) :=
  ((negExt_isSublist p q Ψ ρ).hom_extendHom (negOPE_isSublist p q Ψ) u).symm

/-- A reduction in the algebra without letters is a reduction in the algebra with the letters of `ρ`. -/
theorem reduces_negIncl {x : NegAlgebra (pairsParity (T := T) p) q Ψ} {u : NegAlgebra p q Ψ}
    (h : ReducesModExact (negOPE_isSublist (T := T) p q Ψ).hom (oddCurr T p q Ψ) x u) :
    ReducesModExact (negExtIncl q Ψ ρ) (negIncl q Ψ ρ (oddCurr T p q Ψ)) (negIncl q Ψ ρ x)
      (negIncl q Ψ (hookZeroPart ρ) u) := h.map (negIncl_hom q Ψ)

/-- The currents of `𝔤𝔩(M|L)` for the larger index set reduce to the currents of `𝔤𝔩(M|L)` for `I`. -/
theorem reduces_innerCurr (a b : I) : ReducesModExact (negOPE_isSublist (T := T) p q Ψ).hom (oddCurr T p q Ψ)
    (innerCurr (pairsParity p) q Ψ (.inl a, .inl b)) (innerCurr p q Ψ (a, b)) :=
  (neg_matrixReduces p q Ψ).reduces (.inr a) (.inr b)

variable {q Ψ} {N : Submodule K (NegExt q Ψ ρ)}

/-- **The odd derivation annihilates the values of a homomorphism** `Φ` from `σ` to a subspace `N` on the basis vectors
of `σ` whose weights are zero for all additional indices. -/
theorem oddCurr_homSpace (hσ : ∀ j a, σ.wt j a ≤ 0) (Φ : homSpace (hookExtCurrents q Ψ ρ) N σ)
    (j : {j // σ.IsZeroAt (Equiv.refl (WithPairs I T)) j}) :
    prod (𝕜 := K) 0 (negIncl q Ψ ρ (oddCurr T p q Ψ)) (Φ.1 j) = 0 := by
  rw [oddCurr, map_sum, VertexAlgebraTools.prod_sum_left]
  refine Finset.sum_eq_zero fun t _ => (homSpace_zero Φ.2 (.inr (.inl t), .inr (.inr t)) j).trans ?_
  exact (congrArg _ (σ.act_inr_of_isZeroAt (e := Equiv.refl (WithPairs I T)) hσ j.2 (.inl t) (.inr (.inr t)))).trans
    (map_zero _)

variable (hρ : ∀ j r, ρ.wt j r ≤ 0) (hσ : ∀ j a, σ.wt j a ≤ 0)

section Homomorphisms

variable {N₀ : Submodule K (NegExt q Ψ (hookZeroPart ρ))}
  (hN : ∀ v ∈ N, ∀ u, ReducesModExact (negExtIncl q Ψ ρ) (negIncl q Ψ ρ (oddCurr T p q Ψ)) v u → u ∈ N₀)

include hN in
/-- The classes of the vectors `Φ_s` in the cohomology of the odd derivation form a homomorphism for the zero parts. -/
private theorem reduct_mem_homSpace (Φ : homSpace (hookExtCurrents q Ψ ρ) N σ) :
    (fun j => (negExt_isReduction p q Ψ hρ).reduct (oddCurr_homSpace hσ Φ j)) ∈
      homSpace (hookExtCurrents q Ψ (hookZeroPart ρ)) N₀ (innerZeroPart σ) := by
  have h := negExt_isReduction p q Ψ hρ
  have h0 := fun j => h.reduces_reduct (oddCurr_homSpace hσ Φ j)
  refine ⟨fun j => hN _ (Φ.2.1 j) _ (h0 j), fun x m j => ?_⟩
  -- the products with the currents of `𝔤𝔩(M|L)`
  refine h.unique (h.reduces_prod (reduces_negIncl q Ψ (reduces_innerCurr q Ψ x.1 x.2)) (h0 j) m) ?_
  have h2 : prod (𝕜 := K) (m : ℤ) (negIncl q Ψ ρ (innerCurr (pairsParity p) q Ψ (.inl x.1, .inl x.2))) (Φ.1 j) =
      if m = 0 then Finsupp.linearCombination K Φ.1 (σ.act (.inl x.1, .inl x.2) j) else 0 :=
    Φ.2.2 (.inl x.1, .inl x.2) m j
  rw [h2]
  split_ifs
  · have h3 := σ.mapDomain_zeroPart_act (Equiv.refl (WithPairs I T)) (pairsParity_inl p) x j
    rw [← show Finsupp.mapDomain Subtype.val ((innerZeroPart σ).act x j) = σ.act (.inl x.1, .inl x.2) j from h3,
      Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    exact ReducesModExact.sum _ fun i _ => (h0 i).smul _
  · exact ReducesModExact.zero

/-- **The reduction of the homomorphisms by the odd nilpotent element** `∑_t E_{i_t o_t}`. Let all weights of `ρ` and
`σ` be at most zero, and let the elements of the subspace `N` reduce to elements of the subspace `N₀`. The map sends a
homomorphism `Φ` from `σ` to `N` to the family of the classes of the vectors `Φ_s` in the cohomology of the odd
derivation, where `s` runs over the basis vectors of `σ` whose weights are zero for all additional indices. -/
def oddHomReduction : homSpace (hookExtCurrents q Ψ ρ) N σ →ₗ[K]
    homSpace (hookExtCurrents q Ψ (hookZeroPart ρ)) N₀ (innerZeroPart σ) where
  toFun Φ := ⟨fun j => (negExt_isReduction p q Ψ hρ).reduct (oddCurr_homSpace hσ Φ j),
    by exact reduct_mem_homSpace hρ hσ hN Φ⟩
  map_add' Φ Φ' := by
    have h := negExt_isReduction p q Ψ hρ
    exact Subtype.ext <| funext fun j => (h.reduct_eq_iff (oddCurr_homSpace hσ (Φ + Φ') j)).mpr
      ((h.reduces_reduct (oddCurr_homSpace hσ Φ j)).add (h.reduces_reduct (oddCurr_homSpace hσ Φ' j)))
  map_smul' c Φ := by
    have h := negExt_isReduction p q Ψ hρ
    exact Subtype.ext <| funext fun j => (h.reduct_eq_iff (oddCurr_homSpace hσ (c • Φ) j)).mpr
      ((h.reduces_reduct (oddCurr_homSpace hσ Φ j)).smul c)

/-- The vector `F(Φ)_s` is the only vector to which `Φ_s` reduces, where `F` is the reduction of the homomorphisms. -/
theorem oddHomReduction_apply_eq_iff (Φ : homSpace (hookExtCurrents q Ψ ρ) N σ)
    (j : {j // σ.IsZeroAt (Equiv.refl (WithPairs I T)) j}) (u : NegExt q Ψ (hookZeroPart ρ)) :
    (oddHomReduction hρ hσ hN Φ).1 j = u ↔
      ReducesModExact (negExtIncl q Ψ ρ) (negIncl q Ψ ρ (oddCurr T p q Ψ)) (Φ.1 j) u :=
  (negExt_isReduction p q Ψ hρ).reduct_eq_iff (oddCurr_homSpace hσ Φ j)

/-- **The vectors `Φ_s` reduce to the vectors `F(Φ)_s`**, where `F` is the reduction of the homomorphisms: the vector
`Φ_s` is the sum of the image of `F(Φ)_s` under the inclusion of the algebra for the index set `I` and of a vector `Dy`.
-/
theorem reduces_oddHomReduction (Φ : homSpace (hookExtCurrents q Ψ ρ) N σ)
    (j : {j // σ.IsZeroAt (Equiv.refl (WithPairs I T)) j}) :
    ReducesModExact (negExtIncl q Ψ ρ) (negIncl q Ψ ρ (oddCurr T p q Ψ)) (Φ.1 j) ((oddHomReduction hρ hσ hN Φ).1 j) :=
  (oddHomReduction_apply_eq_iff hρ hσ hN Φ j _).mp rfl

end Homomorphisms

/-! ### The reduction of the line spaces -/

/-- **The odd derivation annihilates the values of an element of the line space** on the basis vectors of `σ` whose
weights are zero for all additional indices. -/
theorem oddCurr_hookLine (hσ : ∀ j a, σ.wt j a ≤ 0) (Φ : hookLine q Ψ ρ σ)
    (j : {j // σ.IsZeroAt (Equiv.refl (WithPairs I T)) j}) :
    prod (𝕜 := K) 0 (negIncl q Ψ ρ (oddCurr T p q Ψ)) (Φ.1 j) = 0 := oddCurr_homSpace hσ Φ j

variable [Finite J]

/-- **The reduction of the line spaces by the odd nilpotent element** `∑_t E_{i_t o_t}`. Let all weights of `ρ` and `σ`
be at most zero. The map sends the homomorphism `Φ` to the family of the classes of the vectors `Φ_s` in the cohomology
of the odd derivation, where `s` runs over the basis vectors of `σ` whose weights are zero for all additional indices.
-/
def oddReduction : hookLine q Ψ ρ σ →ₗ[K] hookLine q Ψ (hookZeroPart ρ) (innerZeroPart σ) :=
  oddHomReduction hρ hσ fun _ hv _ hu => mem_closedWeyl_of_reduces q Ψ hρ hv hu

/-- **The vectors `Φ_s` reduce to the vectors `F(Φ)_s`**, where `F` is the reduction of the line spaces: the vector
`Φ_s` is the sum of the image of `F(Φ)_s` under the inclusion of the algebra for the index set `I` and of a vector `Dy`.
-/
theorem reduces_oddReduction (Φ : hookLine q Ψ ρ σ) (j : {j // σ.IsZeroAt (Equiv.refl (WithPairs I T)) j}) :
    ReducesModExact (negExtIncl q Ψ ρ) (negIncl q Ψ ρ (oddCurr T p q Ψ)) (Φ.1 j) ((oddReduction hρ hσ Φ).1 j) :=
  reduces_oddHomReduction hρ hσ _ Φ j

/-- The vector `F(Φ)_s` is the only vector to which `Φ_s` reduces. -/
theorem oddReduction_apply_eq_iff (Φ : hookLine q Ψ ρ σ) (j : {j // σ.IsZeroAt (Equiv.refl (WithPairs I T)) j})
    (u : NegExt q Ψ (hookZeroPart ρ)) : (oddReduction hρ hσ Φ).1 j = u ↔
      ReducesModExact (negExtIncl q Ψ ρ) (negIncl q Ψ ρ (oddCurr T p q Ψ)) (Φ.1 j) u :=
  oddHomReduction_apply_eq_iff hρ hσ _ Φ j u

/-! ### The action of the cosets -/

section Action

variable [Finite J']

/-- **The reduction is a homomorphism of modules.** Let `C` be an even vertex algebra that maps to the two cosets by
homomorphisms `f` and `f₀`, such that `f(c)` reduces to `f₀(c)` for all `c`. Then the reduction is a homomorphism of
modules over `C`. -/
theorem isHom_oddReduction {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f : VertexAlgHom K C (hookCoset (pairsParity (T := T) p) q Ψ).carrier)
    (f₀ : VertexAlgHom K C (hookCoset p q Ψ).carrier)
    (h : ∀ c, ReducesModExact (negOPE_isSublist (T := T) p q Ψ).hom (oddCurr T p q Ψ) (f c).1 (f₀ c).1) :
    letI := hookLineAct ρ f σ
    letI := hookLineAct (hookZeroPart ρ) f₀ (innerZeroPart σ)
    VertexModule.IsHom K C (oddReduction (q := q) (Ψ := Ψ) hρ hσ) := by
  intro m c Φ
  refine Subtype.ext (funext fun j => (oddReduction_apply_eq_iff hρ hσ _ j _).mpr ?_)
  exact (negExt_isReduction p q Ψ hρ).reduces_prod (reduces_negIncl q Ψ (h c)) (reduces_oddReduction hρ hσ Φ j) m

end Action

end Reduction

/-! ### The action of `W_{1+∞}` -/

section WAlgebra

variable {q Ψ} {ψ : K} {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset (pairsParity (T := T) p) q Ψ).carrier}
  {φ₀ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}

/-- **The homomorphisms from `W_{1+∞}` to the two cosets**, with the explicit fields as the values on `J`, `T`, `V`, are
compatible with the reduction. -/
theorem reduces_hookHom (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField (pairsParity p) q Ψ i)
    (hφ₀ : ∀ i, (φ₀ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) (c : W1Inf K 1 (-Ψ) ψ) :
    ReducesModExact (negOPE_isSublist (T := T) p q Ψ).hom (oddCurr T p q Ψ) (φ c).1 (φ₀ c).1 := by
  have h := (negAlgebra_isReduction (T := T) p q Ψ).toIsOddCharge
  let S : Submodule K (W1Inf K 1 (-Ψ) ψ) :=
    { carrier := {c | ReducesModExact (negOPE_isSublist (T := T) p q Ψ).hom (oddCurr T p q Ψ) (φ c).1 (φ₀ c).1}
      add_mem' := fun {c c'} hc hc' => by
        change ReducesModExact _ _ (φ (c + c')).1 (φ₀ (c + c')).1
        rw [map_add, map_add]
        exact ReducesModExact.add hc hc'
      zero_mem' := by
        change ReducesModExact _ _ (φ 0).1 (φ₀ 0).1
        rw [map_zero, map_zero]
        exact ReducesModExact.zero
      smul_mem' := fun a c hc => by
        change ReducesModExact _ _ (φ (a • c)).1 (φ₀ (a • c)).1
        rw [map_smul, map_smul]
        exact ReducesModExact.smul a hc }
  have hS : vertexClosure K (Set.range (W1Inf.lowSpin 1 (-Ψ) ψ)) ≤ S := vertexClosure_le ⟨by
      change ReducesModExact _ _ (φ (vac (𝕜 := K))).1 (φ₀ (vac (𝕜 := K))).1
      rw [φ.map_vac, φ₀.map_vac]
      exact ReducesModExact.vac, by
      rintro _ ⟨i, rfl⟩
      change ReducesModExact _ _ (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 (φ₀ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1
      rw [hφ, hφ₀]
      exact reduces_hookField p q Ψ i, fun m c c' hc hc' => by
      change ReducesModExact _ _ (φ (prod (𝕜 := K) m c c')).1 (φ₀ (prod (𝕜 := K) m c c')).1
      rw [φ.map_prod, φ₀.map_prod]
      exact h.reduces_prod hc hc' m⟩
  exact hS (W1Inf.vertexClosure_lowSpin 1 (-Ψ) ψ ▸ Submodule.mem_top)

variable {ρ : GlRep K (rowParity (n := n) (pairsParity (T := T) p)) J} {σ : GlRep K (pairsParity (T := T) p) J'}

/-- **The reduction of the line spaces is linear over `W_{1+∞}`.** Let all weights of `ρ` and `σ` be at most zero. The
algebra `W_{1+∞}` acts on the two line spaces by homomorphisms `φ` and `φ₀` to the two cosets that map `J`, `T`, `V` to
the explicit fields `hookField`. -/
theorem isHom_oddReduction_of_hookField [Finite J] [Finite J'] (hρ : ∀ j r, ρ.wt j r ≤ 0) (hσ : ∀ j a, σ.wt j a ≤ 0)
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField (pairsParity p) q Ψ i)
    (hφ₀ : ∀ i, (φ₀ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) :
    letI := hookLineAct ρ φ σ
    letI := hookLineAct (hookZeroPart ρ) φ₀ (innerZeroPart σ)
    VertexModule.IsHom K (W1Inf K 1 (-Ψ) ψ) (oddReduction (q := q) (Ψ := Ψ) hρ hσ) :=
  isHom_oddReduction hρ hσ φ φ₀ (reduces_hookHom hφ hφ₀)

end WAlgebra

end W1Infinity.BRST.Hook
