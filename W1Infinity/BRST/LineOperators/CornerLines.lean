module

public import W1Infinity.BRST.LineOperators.CornerFields
public import W1Infinity.BRST.LineOperators.Spaces.HookLineCohomology
public import W1Infinity.BRST.LineOperators.Spaces.LineCohomology
public import W1Infinity.BRST.LineOperators.LineRepresentations
public import W1Infinity.Boxes.PlanePartitionModules

import W1Infinity.BRST.LineOperators.LineTheorem

/-!
# The modules of the line operators of `Y_{L,M,N}[Ψ]`

Let `K` be a field that contains `ℚ`, and let `Ψ ∈ K`. For all natural numbers `L`, `M`, `N` let `Y_{L,M,N}[Ψ]` be the
algebra `brstCorner L M N Ψ` of Gaiotto and Rapčák (arXiv:1703.00982), defined by Drinfeld–Sokolov and BRST reduction.
In the gauge theory three regions with the gauge groups `U(L)`, `U(M)`, `U(N)` meet at a corner, and line operators on
the interfaces between the regions define modules of `Y_{L,M,N}[Ψ]`. For two of the three interfaces the paper describes
the modules by the same reduction (section 6.1): one replaces the affine algebras by Weyl modules. This file contains
this definition for all `L`, `M`, `N`, and the structure theorem for irrational `Ψ`.

**The labels.** Let `l` and `m` be Young diagrams. Their cells are the pairs (row, column), counted from zero.

* `l` belongs to a line operator on the interface between the regions with the gauge groups `U(N)` and `U(L)`. It is the
  label of an irreducible representation of `𝔤𝔩(N|L)`, so the cell `(N, L)` does not belong to `l`. In the paper the
  modules for these lines are called `W`.
* `m` belongs to a line operator on the interface between the regions with the gauge groups `U(M)` and `U(L)`. It is the
  label of an irreducible representation of `𝔤𝔩(M|L)`, so the cell `(M, L)` does not belong to `m`. In the paper the
  modules for these lines are called `D`. Their labels belong to `U(L|M)`, so they are the transposed diagrams `mᵗ`.

The representations are the irreducible submodules of the tensor powers of the defining representation or of its dual.
They are labelled by the Young diagrams that do not contain the given cell. Other finite dimensional representations,
for example the irreducible ones that occur only in tensor products of both kinds, are not considered.

**The definition.** `brstLine L M N Ψ l m i` is the BRST cohomology in the ghost number `i ∈ ℤ`, as a module over
`Y_{L,M,N}[Ψ]`. In the definition of the algebra `V^Ψ(𝔤𝔩(N|L))` is replaced by the Weyl module for the label `l`, and
`V^{1-Ψ}(𝔤𝔩(M|L))` by the Weyl module for the label `m`. For `N = M` the matter algebra contains the additional pairs
`Sb`, and for `N ≠ M` one takes the Drinfeld–Sokolov reduction of the Weyl module for the larger one of the two
algebras. The definition makes sense for every `Ψ`.

**The theorem.** Let `Ψ` be irrational, that is, not a rational number, and let `(N, L) ∉ l` and `(M, L) ∉ m`.

* `subsingleton_brstLine`: **the cohomology vanishes in all ghost numbers except zero.**
* `isPlanePartitionModule_brstLine`: **in the ghost number zero it is the module of the plane partitions with the
  asymptotic Young diagrams `(∅, l, mᵗ)` that do not contain the box `(L, M, N)`.** Boxes are counted from `(0, 0, 0)`,
  and `mᵗ` is the transposed diagram. The legs, the smallest set of boxes with these asymptotic diagrams, consist of the
  boxes `(b₁, b₂, b₃)` with `(b₃, b₁) ∈ l` or `(b₂, b₁) ∈ m`. The algebra `W_{1+∞}` with the parameters
  `(ε₁, ε₂, ε₃) = (1, -Ψ, Ψ - 1)` acts through the homomorphism `brstHom` onto `Y_{L,M,N}[Ψ]`. The module is generated
  by a highest weight vector, and it has a basis of joint eigenvectors of the Cartan elements `ψ_n` of the affine
  Yangian that is labelled by these plane partitions (`IsPlanePartitionModule`).
* `annihilator_brstLine`: the algebra `Y_{L,M,N}[Ψ]` acts faithfully on the module.

In particular the number of the states of every conformal weight is a number of plane partitions
(`finrank_eigenspace_brstLine` in `CornerLineModules`). For irrational `Ψ` this proves the conjecture on the characters
in section 9.4 of arXiv:1703.00982 for `M_{λ,μ,ν} = W_μ × H_λ × D_ν` with `λ = ∅`, `μ = l`, `ν = mᵗ`, if `l` or `m` is
empty. For two nonempty labels it proves the same statement for the modules defined here, see **Two labels**.

`CornerLineModules` contains also the lowest conformal weight, the charge, the condition for irreducibility, and the
classification. `LineChoices` shows that the choices in the definition do not matter, and `LineTriality` contains the
symmetry under permutations of `L`, `M`, `N`. The theorem for an arbitrary finite set of indices, arbitrary
representations with the given labels and an arbitrary column in the good grading is in `LineTheorem`.

**The variances.** The two labels have opposite variances. For `N ≥ M` the representation for `l` is of contravariant
type: up to a change of all parities it is a submodule of a tensor power of the dual of `K^{N|L}`. The representation
for `m` is of covariant type: up to a change of all parities it is a submodule of a tensor power of `K^{M|L}`. For
`N < M` it is the other way round, because in the definition of the algebra the two factors are exchanged. With this
convention, and with the fields `J`, `T`, `V` of `brstField`, the legs are `(∅, l, mᵗ)` in all cases. If one replaces
both representations by their duals, then one expects the charge conjugate module, that is, the same space with the
action of `W_{1+∞}` composed with the automorphism `J ↦ -J`, `T ↦ T`, `V ↦ -V` (`W1Inf.duality`). This is not proved
here.

The paper does not fix the relative variance of the two labels. In its examples (sections 7.2 and 8.2) labels of the
same sign belong to representations of the same variance. With this reading plane partitions in general do not count the
states if both labels are nontrivial. For example, for `(L, M, N) = (0, 1, 2)` and one cell in each diagram the contour
integral of section 8.2 with the factors of (8.37) and (8.39) gives `q + 3q² + ⋯`, and the plane partitions give
`1 + 2q + 5q² + ⋯`. Procházka and Rapčák also use opposite variances in this example (arXiv:1711.06888, appendix C.4).

**Two labels.** The paper defines the module with two labels as the fusion product of the modules `W` and `D`, and it
computes the character by inserting both representations in the reduction. Here the reduction with both Weyl modules is
the definition. That it is the fusion product is not proved.

*Proof.* For `N ≥ M` the statements are the theorems of `LineTheorem`. For `N < M` these theorems, for `1 - Ψ` in place
of `Ψ`, give a module of plane partitions for the parameters `(1, Ψ - 1, -Ψ)`, the legs `(∅, m, lᵗ)` and the box
`(L, N, M)`. The exchange of `ε₂` and `ε₃` turns this into the statement of the theorem
(`isPlanePartitionModule_exchange`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra W1Inf Hook

universe u

variable {K : Type u} [Field K] [Algebra ℚ K]

/-! ### Modules together with their vector spaces -/

/-- A module over the vertex algebra `A`, together with its underlying vector space. -/
structure BundledVertexModule (A : BundledVertexAlgebra K) where
  /-- The vector space. -/
  carrier : Type u
  /-- The addition. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The multiplication with scalars. -/
  [module : Module K carrier]
  /-- The action of the modes of the elements of `A`. -/
  [vertexModule : VertexModule K A.carrier carrier]

attribute [instance] BundledVertexModule.addCommGroup BundledVertexModule.module BundledVertexModule.vertexModule

/-- A module over a vertex algebra `B` is a module over every vertex algebra that is equal to `B`. This is needed
because the algebra `Y_{L,M,N}[Ψ]` is defined by a distinction of cases. -/
def BundledVertexModule.ofEq {A B : BundledVertexAlgebra K} (e : A = B) (U : BundledVertexModule B) :
    BundledVertexModule A := e ▸ U

/-! ### The definition -/

section Cohomology

variable {I J J' : Type} [Fintype I] [DecidableEq I] {p : I → Parity}

/-- The line cohomology for `N = M` in the ghost number `i`, as a module over the BRST reduction `matterH0 p Ψ`. -/
def matterLineModule (Ψ : K) (ρ : GlRep K p J) (μ : GlRep K p J') (i : ℤ) :
    BundledVertexModule (⟨matterH0 p Ψ⟩ : BundledVertexAlgebra K) :=
  letI := matterLineCohomologyModule Ψ ρ μ i
  ⟨matterLineCohomology Ψ ρ μ i⟩

/-- The line cohomology for `N = M + n` in the ghost number `i`, as a module over the BRST reduction
`hookBRSTH0 p q Ψ`. -/
def Hook.hookLineModule {n : ℕ} (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) (μ : GlRep K p J') (i : ℤ) :
    BundledVertexModule (⟨hookBRSTH0 p q Ψ⟩ : BundledVertexAlgebra K) :=
  letI := hookLineCohomologyModule q Ψ ρ μ i
  ⟨hookLineCohomology q Ψ ρ μ i⟩

end Cohomology

/-- **The module of the line operators of `Y_{L,M,N}[Ψ]` with the labels `l` and `m`**, in the ghost number `i`. The
Young diagram `l` is the label of a representation of `𝔤𝔩(N|L)`, and `m` is the label of a representation of `𝔤𝔩(M|L)`.
The module is the BRST cohomology of the complexes that define the algebra (`brstCorner`), with Weyl modules in place of
the affine algebras:

* for `N > M` the cohomology of `A_l ⊗ V^{1-Ψ}_m ⊗ ghosts` relative to `𝔤𝔩(M|L)`, where `A_l` is the Drinfeld–Sokolov
  reduction of the Weyl module `V^Ψ_l` of `V^Ψ(𝔤𝔩(N|L))` for a Jordan block of the size `N - M`,
* for `N < M` the cohomology of `A_m ⊗ V^Ψ_l ⊗ ghosts` relative to `𝔤𝔩(N|L)`, where `A_m` is the Drinfeld–Sokolov
  reduction of the Weyl module `V^{1-Ψ}_m` of `V^{1-Ψ}(𝔤𝔩(M|L))` for a Jordan block of the size `M - N`,
* for `N = M` the cohomology of `V^Ψ_l ⊗ Sb ⊗ V^{1-Ψ}_m ⊗ ghosts` relative to `𝔤𝔩(N|L)`.

For `N ≥ M` the representation for `l` is of contravariant type and the one for `m` is of covariant type. For `N < M` it
is the other way round. The labels have to satisfy `(N, L) ∉ l` and `(M, L) ∉ m`. For other Young diagrams there are no
such representations, and the definition has no meaning. For `l = m = ∅` one gets the algebra itself, if `Ψ` is
irrational (`exists_brstLine_bot_equiv` in `CornerLineModules`). -/
def brstLine (L M N : ℕ) (Ψ : K) (l m : YoungDiagram) (i : ℤ) : BundledVertexModule (brstCorner L M N Ψ) :=
  if h : M < N then .ofEq (brstCorner_of_lt L h Ψ) (hookLineModule (middleColumn (Nat.sub_pos_of_lt h)) Ψ
    (contraRep K (rowParity (blockParity M L)) l) (coRep K (blockParity M L) m) i)
  else if h' : N < M then .ofEq (brstCorner_of_gt L h' Ψ) (hookLineModule (middleColumn (Nat.sub_pos_of_lt h')) (1 - Ψ)
    (contraRep K (rowParity (blockParity N L)) m) (coRep K (blockParity N L) l) i)
  else .ofEq (brstCorner_of_eq L (by omega) Ψ)
    (matterLineModule Ψ (contraRep K (blockParity N L) l) (coRep K (blockParity N L) m) i)

/-- The definition of the module of the line operators for `N > M`. -/
theorem brstLine_of_lt (L : ℕ) {M N : ℕ} (h : M < N) (Ψ : K) (l m : YoungDiagram) (i : ℤ) : brstLine L M N Ψ l m i =
    .ofEq (brstCorner_of_lt L h Ψ) (hookLineModule (middleColumn (Nat.sub_pos_of_lt h)) Ψ
      (contraRep K (rowParity (blockParity M L)) l) (coRep K (blockParity M L) m) i) := dite_eq_left h

/-- The definition of the module of the line operators for `N < M`. -/
theorem brstLine_of_gt (L : ℕ) {M N : ℕ} (h : N < M) (Ψ : K) (l m : YoungDiagram) (i : ℤ) : brstLine L M N Ψ l m i =
    .ofEq (brstCorner_of_gt L h Ψ) (hookLineModule (middleColumn (Nat.sub_pos_of_lt h)) (1 - Ψ)
      (contraRep K (rowParity (blockParity N L)) m) (coRep K (blockParity N L) l) i) :=
  (dite_eq_right h.not_gt).trans (dite_eq_left h)

/-- The definition of the module of the line operators for `N = M`. -/
theorem brstLine_of_eq (L : ℕ) {M N : ℕ} (h : M = N) (Ψ : K) (l m : YoungDiagram) (i : ℤ) : brstLine L M N Ψ l m i =
    .ofEq (brstCorner_of_eq L h Ψ)
      (matterLineModule Ψ (contraRep K (blockParity N L) l) (coRep K (blockParity N L) m) i) :=
  (dite_eq_right h.not_lt).trans (dite_eq_right h.not_gt)

/-! ### Equal algebras -/

section Equality

/-- The change of the algebra along an equation does not change the vector space. -/
private theorem subsingleton_ofEq {A B : BundledVertexAlgebra K} (e : A = B) {U : BundledVertexModule B}
    (h : Subsingleton U.carrier) : Subsingleton (U.ofEq e).carrier := by subst e; exact h

/-- The change of the algebra along an equation does not change the annihilator. -/
private theorem annihilator_ofEq {A B : BundledVertexAlgebra K} (e : A = B) {U : BundledVertexModule B}
    (h : VertexModule.annihilator K B.carrier U.carrier = ⊥) :
    VertexModule.annihilator K A.carrier (U.ofEq e).carrier = ⊥ := by subst e; exact h

/-- The change of the algebra along an equation does not change the module of `W_{1+∞}`. -/
private theorem isPlanePartitionModule_ofEq {A B : BundledVertexAlgebra K} (e : A = B) {U : BundledVertexModule B}
    {ε₁ ε₂ ψ : K} {Λ : Fin 3 → YoungDiagram} {N N' : Box} (hN : N' = N) {f : Fin 3 → B.carrier}
    (h : ∀ φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) B.carrier, (∀ i, φ (W1Inf.lowSpin ε₁ ε₂ ψ i) = f i) →
      letI := VertexModule.comap (M := U.carrier) φ; IsPlanePartitionModule ε₁ ε₂ ψ Λ N' U.carrier)
    (φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) A.carrier)
    (hφ : ∀ i, φ (W1Inf.lowSpin ε₁ ε₂ ψ i) = BundledVertexAlgebra.elementOfEq e (f i)) :
    letI := VertexModule.comap (M := (U.ofEq e).carrier) φ
    IsPlanePartitionModule ε₁ ε₂ ψ Λ N (U.ofEq e).carrier := by
  subst e hN; exact h φ hφ

end Equality

/-! ### The theorem for irrational `Ψ` -/

section Main

variable {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (L M N : ℕ) {l m : YoungDiagram}

include hΨ in
/-- **For irrational `Ψ` the cohomology that defines the modules of the line operators vanishes in all ghost numbers
except zero.** -/
theorem subsingleton_brstLine (l m : YoungDiagram) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (brstLine L M N Ψ l m i).carrier := by
  unfold brstLine
  split_ifs with h h'
  · exact subsingleton_ofEq _ (hookLineCohomology_eq_zero hΨ _ (isIrreducible_coRep K _ _) hi)
  · exact subsingleton_ofEq _ (hookLineCohomology_eq_zero (one_sub_irrational hΨ) _ (isIrreducible_coRep K _ _) hi)
  · exact subsingleton_ofEq _ (matterLineCohomology_eq_zero hΨ _ (isIrreducible_coRep K _ _) hi)

variable {L M N}

/-- **The modules of the line operators of `Y_{L,M,N}[Ψ]` are modules of plane partitions.** Let `Ψ` be irrational, let
`L`, `M`, `N` be arbitrary natural numbers, and let `l` and `m` be Young diagrams with `(N, L) ∉ l` and `(M, L) ∉ m`.
The algebra `W_{1+∞}` with the parameters `(1, -Ψ, Ψ - 1)` acts on the module `brstLine L M N Ψ l m 0` through the
homomorphism `brstHom` onto `Y_{L,M,N}[Ψ]`. The module is generated by a highest weight vector, and it has a basis of
joint eigenvectors of the `ψ_n` that is labelled by the plane partitions with the asymptotic Young diagrams `(∅, l, mᵗ)`
that do not contain the box `(L, M, N)`. The eigenvalues are those of the plane partitions
(`IsPlanePartitionModule`). -/
theorem isPlanePartitionModule_brstLine (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) :
    letI := VertexModule.comap (M := (brstLine L M N Ψ l m 0).carrier) (brstHom hΨ L M N)
    IsPlanePartitionModule 1 (-Ψ) (brstLevel L M N Ψ) ![⊥, l, m.transpose] ![L, M, N]
      (brstLine L M N Ψ l m 0).carrier := by
  have hφ := brstHom_lowSpin hΨ L M N
  generalize brstHom hΨ L M N = φ at hφ ⊢
  unfold brstField at hφ
  rcases lt_trichotomy M N with h | rfl | h
  · simp only [dite_eq_left h] at hφ
    rw [brstLine_of_lt L h]
    refine isPlanePartitionModule_ofEq (N' := ![oddCount (blockParity M L), evenCount (blockParity M L),
      evenCount (blockParity M L) + (N - M)]) _ ?_ (fun φ hφ => ?_) φ hφ
    · rw [evenCount_blockParity, oddCount_blockParity, Nat.add_sub_cancel' h.le]
    · refine isPlanePartitionModule_hookLineCohomology hΨ (isContravariant_contraRep K ?_)
        (isCovariant_coRep K (inHook_blockParity.mpr hm)) hφ
      rwa [inHook_rowParity, Nat.add_sub_cancel' h.le]
  · simp only [dite_eq_right (lt_irrefl M)] at hφ
    rw [brstLine_of_eq L rfl]
    refine isPlanePartitionModule_ofEq (N' := ![oddCount (blockParity M L), evenCount (blockParity M L),
      evenCount (blockParity M L)]) _ ?_ (fun φ hφ => ?_) φ hφ
    · rw [evenCount_blockParity, oddCount_blockParity]
    · exact isPlanePartitionModule_matterLineCohomology hΨ (isContravariant_contraRep K (inHook_blockParity.mpr hl))
        (isCovariant_coRep K (inHook_blockParity.mpr hm)) hφ
  · simp only [dite_eq_right h.not_gt, dite_eq_left h] at hφ
    rw [brstLine_of_gt L h]
    refine isPlanePartitionModule_ofEq (N' := ![oddCount (blockParity N L), evenCount (blockParity N L) + (M - N),
      evenCount (blockParity N L)]) _ ?_ (fun φ hφ => ?_) φ hφ
    · rw [evenCount_blockParity, oddCount_blockParity, Nat.add_sub_cancel' h.le]
    · refine isPlanePartitionModule_hookLineCohomology_one_sub hΨ (isContravariant_contraRep K ?_)
        (isCovariant_coRep K (inHook_blockParity.mpr hl)) hφ
      rwa [inHook_rowParity, Nat.add_sub_cancel' h.le]

include hΨ in
/-- **The algebra `Y_{L,M,N}[Ψ]` acts faithfully on the modules of the line operators**, for irrational `Ψ` and all
labels with `(N, L) ∉ l` and `(M, L) ∉ m`: only the element zero of the algebra acts by zero. -/
theorem annihilator_brstLine (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) :
    VertexModule.annihilator K (brstCorner L M N Ψ).carrier (brstLine L M N Ψ l m 0).carrier = ⊥ := by
  rcases lt_trichotomy M N with h | rfl | h
  · rw [brstLine_of_lt L h]
    refine annihilator_ofEq _ (annihilator_hookLineCohomology hΨ (isContravariant_contraRep K ?_)
      (isCovariant_coRep K (inHook_blockParity.mpr hm)))
    rwa [inHook_rowParity, Nat.add_sub_cancel' h.le]
  · rw [brstLine_of_eq L rfl]
    exact annihilator_ofEq _ (annihilator_matterLineCohomology hΨ
      (isContravariant_contraRep K (inHook_blockParity.mpr hl)) (isCovariant_coRep K (inHook_blockParity.mpr hm)))
  · rw [brstLine_of_gt L h]
    refine annihilator_ofEq _ (annihilator_hookLineCohomology (one_sub_irrational hΨ)
      (isContravariant_contraRep K ?_) (isCovariant_coRep K (inHook_blockParity.mpr hl)))
    rwa [inHook_rowParity, Nat.add_sub_cancel' h.le]

end Main

end W1Infinity.BRST
