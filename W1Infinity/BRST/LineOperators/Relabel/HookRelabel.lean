module

public import W1Infinity.BRST.Hook.ColumnTriples
public import W1Infinity.BRST.Hook.InnerCurrents
public import W1Infinity.BRST.Hook.Quotient
public import W1Infinity.BRST.LineOperators.Relabel.GlReindexing

import Mathlib.Tactic.FinCases

/-!
# The Drinfeld–Sokolov reduction with other names for the indices

Let `e : I' ≃ I` be a bijection of two finite sets of indices that respects the parities, `p'(a) = p(e(a))`, and let
`n ≥ 1`. The bijection extends to the rows of the matrices of `𝔤𝔩(M+n|L)`: the rows of the block are fixed, and the row
`a ∈ I'` is mapped to the row `e(a)` (`rowCongr`). It respects the columns, so it defines isomorphisms of all objects
that belong to the Drinfeld–Sokolov reduction, for every number `Ψ`.

* `hookRelabel q e hp Ψ`: the isomorphism of the BRST complexes. It maps the currents, the ghosts, the hatted currents
  and the BRST vector to the corresponding ones (`hookRelabel_curr`, `hookRelabel_ghost`, `hookRelabel_hat`,
  `hookRelabel_q`). So it commutes with the BRST operators (`hookRelabel_Q`).
* `negRelabel q e hp Ψ`: **the isomorphism of the affine algebras of `𝔭`**. It maps `Ê_rs` to the hatted current of the
  corresponding rows (`negRelabel_neg`), the closed vectors onto the closed vectors (`negRelabel_mem_hookClosed_iff`),
  and the coset onto the coset (`negRelabel_mem_hookCoset_iff`, `hookCosetRelabelHom`).
* `negRelabel_hookField`: **it maps the fields `J`, `T`, `V` to the fields `J`, `T`, `V`.**
* `exists_hookHom`: **the homomorphism from `W_{1+∞}` to the coset** for irrational `Ψ`, for an arbitrary finite set of
  indices. It maps `J`, `T`, `V` to the explicit fields, it is surjective, and its kernel is the ideal of the box
  `(L, M, M + n)`. The theorem `exists_hook_hom` is the special case `I = {0, …, k-1}`. There is only one homomorphism
  with these values (`hookHom_unique`).
* `negRelabel_hookHom`: the homomorphisms from `W_{1+∞}` to the two cosets with these values correspond to each other.
  For arbitrary `Ψ` the homomorphism exists for the set `I'` if it exists for `I` (`exists_hookHom_relabel`).

*Proofs.* The lists of operator products of the generators are the same up to the names (`Reindexing`), and this gives
the isomorphisms of the algebras. All other objects are given by formulas in the generators, with sums over the indices
or over the matrix units of positive degree, so one has to rename the summation variables.

The formulas for the fields `J`, `T`, `V` contain divisions by `Ψ` and `Ψ - 1`. So the statements on these fields have a
meaning only for `Ψ ≠ 0, 1`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra W1Infinity.Fock VertexSuperAlgebra LinearOPE W1Inf
open Cohomology.GlSuper (gl glBracket_apply)
open scoped TensorProduct

/-! ### Rows -/

section Rows

variable {I I' : Type*} {n : ℕ} {p : I → Parity} {p' : I' → Parity} (q : Fin n) (e : I' ≃ I)

variable (n) in
/-- **The bijection of the rows** that belongs to a bijection `e` of the indices. It fixes the rows of the block and
maps the row `a` to the row `e(a)`. -/
def rowCongr : Row n I' ≃ Row n I := (Equiv.refl (Fin n)).sumCongr e

/-- The bijection of the rows respects the parities. -/
theorem rowParity_rowCongr (hp : ∀ a, p' a = p (e a)) (r : Row n I') :
    rowParity p' r = rowParity p (rowCongr n e r) := by
  rcases r with i | a
  · rfl
  · exact hp a

/-- The bijection of the rows respects the columns. -/
theorem col_rowCongr (r : Row n I') : col q (rowCongr n e r) = col q r := by rcases r with i | a <;> rfl

/-- The bijection of the rows respects the degrees of the matrix units. -/
theorem deg_rowCongr (x : Row n I' × Row n I') : deg q (rowCongr n e x.1, rowCongr n e x.2) = deg q x := by
  rw [deg, deg, col_rowCongr, col_rowCongr]

/-- The bijection of the matrix units of positive degree. -/
def posCongr : Pos I' q ≃ Pos I q :=
  ((rowCongr n e).prodCongr (rowCongr n e)).subtypeEquiv fun x => by
    rw [show (rowCongr n e).prodCongr (rowCongr n e) x = (rowCongr n e x.1, rowCongr n e x.2) from rfl, deg_rowCongr]

/-- The bijection of the matrix units of degree `≤ 0`. -/
def negCongr : Neg I' q ≃ Neg I q :=
  ((rowCongr n e).prodCongr (rowCongr n e)).subtypeEquiv fun x => by
    rw [show (rowCongr n e).prodCongr (rowCongr n e) x = (rowCongr n e x.1, rowCongr n e x.2) from rfl, deg_rowCongr]

/-- The character of `𝔪` has the same values on the corresponding matrix units. -/
private theorem character_rowCongr {K : Type*} [CommRing K] (x : Row n I' × Row n I') :
    character K (rowCongr n e x.1, rowCongr n e x.2) = character K x := by
  obtain ⟨i | a, j | b⟩ := x <;> rfl

end Rows

variable {K : Type*} [Field K] [Algebra ℚ K] {I I' : Type*} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {n : ℕ} {p : I → Parity} {p' : I' → Parity} (q : Fin n) (e : I' ≃ I) (hp : ∀ a, p' a = p (e a)) (Ψ : K)

/-! ### Structure constants -/

section Constants

omit [Algebra ℚ K]
include hp

/-- The structure constants of `𝔤𝔩(M+n|L)` for the corresponding matrix units are the same. -/
private theorem gl_f_rowCongr (x y z : Row n I' × Row n I') :
    (gl K (rowParity (n := n) p')).f x y z = (gl K (rowParity (n := n) p)).f (rowCongr n e x.1, rowCongr n e x.2)
      (rowCongr n e y.1, rowCongr n e y.2) (rowCongr n e z.1, rowCongr n e z.2) :=
  (glBracket_apply K _ x y z).symm.trans ((glBracket_comp_equiv (rowCongr n e) (rowParity_rowCongr e hp) x y z).trans
    (glBracket_apply K _ _ _ _))

/-- The corresponding matrix units have the same parity. -/
private theorem gl_par_rowCongr (x : Row n I' × Row n I') : (gl K (rowParity (n := n) p')).par x =
    (gl K (rowParity (n := n) p)).par (rowCongr n e x.1, rowCongr n e x.2) := by
  change rowParity p' x.1 + rowParity p' x.2 = rowParity p _ + rowParity p _
  rw [rowParity_rowCongr e hp, rowParity_rowCongr e hp]

/-- **The hatted currents of `𝔭`** for the two sets of indices have the same operator products. -/
theorem isReindexing_negOPE : IsReindexing (negOPE p' q Ψ) (negOPE p q Ψ) (negCongr q e) where
  par x := gl_par_rowCongr (K := K) e hp x.1
  lin x y z := glBracket_comp_equiv (rowCongr n e) (rowParity_rowCongr e hp) x.1 y.1 z.1
  simple _ _ := rfl
  double x y := by
    change columnForm p' q Ψ x.1 y.1 = columnForm p q Ψ (rowCongr n e x.1.1, rowCongr n e x.1.2)
      (rowCongr n e y.1.1, rowCongr n e y.1.2)
    simp only [columnForm, columnDim, deg_rowCongr, col_rowCongr, sdim_comp_equiv K e hp,
      strForm_comp_equiv (rowCongr n e) (rowParity_rowCongr e hp),
      strace_comp_equiv (rowCongr n e) (rowParity_rowCongr e hp)]

/-- The corresponding ghosts have the same parity. -/
theorem ghostPar_posCongr (a : Pos I' q) :
    (posLie K p' q).ghostPar a = (posLie K p q).ghostPar (posCongr q e a) :=
  congrArg (· + Parity.odd) (gl_par_rowCongr (K := K) e hp a.1)

/-- **The generators of the BRST complex** for the two sets of indices have the same operator products. -/
theorem isReindexing_complexOPE : IsReindexing (complexOPE p' q Ψ) (complexOPE p q Ψ)
    (((rowCongr n e).prodCongr (rowCongr n e)).sumCongr ((posCongr q e).sumCongr (posCongr q e))) :=
  (isReindexing_level (rowCongr n e) (rowParity_rowCongr e hp) Ψ).sum
    (isReindexing_pairOPE (posCongr q e) (ghostPar_posCongr (K := K) q e hp))

end Constants

/-! ### The complex -/

section Complex

/-- **The isomorphism of the BRST complexes** that belongs to a bijection of the indices. It maps the currents and the
ghosts to the currents and the ghosts of the corresponding matrix units. -/
def hookRelabel : VertexAlgHom K (HookComplex p' q Ψ) (HookComplex p q Ψ) :=
  superTensorHom (isReindexing_level (rowCongr n e) (rowParity_rowCongr e hp) Ψ).hom
    (isReindexing_pairOPE (posCongr q e) (ghostPar_posCongr (K := K) q e hp)).hom

/-- The homomorphism of the complexes is bijective. -/
theorem hookRelabel_bijective : Function.Bijective (hookRelabel q e hp Ψ) :=
  superTensorHom_bijective (IsReindexing.hom_bijective _) (IsReindexing.hom_bijective _)

/-- The image of the current of a matrix unit is the current of the corresponding matrix unit. -/
theorem hookRelabel_curr (x : Row n I' × Row n I') : hookRelabel q e hp Ψ (hookCurr p' q Ψ x) =
    hookCurr p q Ψ (rowCongr n e x.1, rowCongr n e x.2) := by
  rw [hookCurr, CosetInvariants.tensorInlHom_apply, hookRelabel, superTensorHom_tmul, VertexAlgHom.map_vac,
    IsReindexing.hom_gen]
  rfl

/-- The images of the ghosts are the ghosts of the corresponding matrix units. -/
theorem hookRelabel_ghost (a : Pos I' q ⊕ Pos I' q) : hookRelabel q e hp Ψ ((hookGhosts p' q Ψ).φ a) =
    (hookGhosts p q Ψ).φ (Sum.map (posCongr q e) (posCongr q e) a) := by
  change hookRelabel q e hp Ψ (vac (𝕜 := K) ⊗ₜ[K] Voa.gen _ a) = vac (𝕜 := K) ⊗ₜ[K] Voa.gen _ _
  rw [hookRelabel, superTensorHom_tmul, VertexAlgHom.map_vac, IsReindexing.hom_gen]
  rfl

/-- The images of the products of two ghosts. -/
private theorem hookRelabel_E (a b : Pos I' q) : hookRelabel q e hp Ψ ((hookGhosts p' q Ψ).E a b) =
    (hookGhosts p q Ψ).E (posCongr q e a) (posCongr q e b) := by
  rw [Cohomology.GhostFields.E, VertexAlgHom.map_prod, Cohomology.GhostFields.b, Cohomology.GhostFields.c,
    hookRelabel_ghost, hookRelabel_ghost]
  rfl

/-- **The images of the hatted currents** are the hatted currents. -/
theorem hookRelabel_hat (x : Row n I' × Row n I') : hookRelabel q e hp Ψ (hat p' q Ψ x) =
    hat p q Ψ (rowCongr n e x.1, rowCongr n e x.2) := by
  have hs : (gl K (rowParity (n := n) p')).s x =
      (gl K (rowParity (n := n) p)).s (rowCongr n e x.1, rowCongr n e x.2) := by
    rw [Cohomology.SuperLie.s, gl_par_rowCongr e hp]
    rfl
  rw [hat, hat, map_add, map_smul, map_sum, hookRelabel_curr, hs, ← (posCongr q e).sum_comp]
  refine congrArg (fun z => _ + _ • z) (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_sum, ← (posCongr q e).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hookRelabel_E, gl_f_rowCongr e hp]
  rfl

/-- **The image of the BRST vector** is the BRST vector. -/
theorem hookRelabel_q : hookRelabel q e hp Ψ (hookMatter p' q Ψ).q = (hookMatter p q Ψ).q := by
  -- the matter currents, the ghost currents and the ghosts `c`
  have hK : ∀ a, hookRelabel q e hp Ψ ((hookMatter p' q Ψ).K a) = (hookMatter p q Ψ).K (posCongr q e a) := fun a => by
    change hookRelabel q e hp Ψ (hookCurr p' q Ψ a.1 + character K a.1 • vac (𝕜 := K)) =
      hookCurr p q Ψ (posCongr q e a).1 + character K (posCongr q e a).1 • vac (𝕜 := K)
    rw [map_add, map_smul, VertexAlgHom.map_vac, hookRelabel_curr, ← character_rowCongr e a.1]
    rfl
  have hJ : ∀ a, hookRelabel q e hp Ψ ((hookGhosts p' q Ψ).J a) = (hookGhosts p q Ψ).J (posCongr q e a) := fun a => by
    have h1 : (posLie K p' q).par a = (posLie K p q).par (posCongr q e a) := gl_par_rowCongr (K := K) e hp a.1
    rw [Cohomology.GhostFields.J, Cohomology.GhostFields.J, Cohomology.GhostFields.matrixCurrent,
      Cohomology.GhostFields.matrixCurrent, map_smul, map_sum, h1, ← (posCongr q e).sum_comp]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_sum, ← (posCongr q e).sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hookRelabel_E]
    exact congrArg (· • _) (gl_f_rowCongr e hp a.1 i.1 j.1)
  have hc : ∀ a, hookRelabel q e hp Ψ ((hookGhosts p' q Ψ).c a) = (hookGhosts p q Ψ).c (posCongr q e a) := fun a =>
    hookRelabel_ghost q e hp Ψ (.inl a)
  have ht : ∀ a, hookRelabel q e hp Ψ ((hookMatter p' q Ψ).tot a) = (hookMatter p q Ψ).tot (posCongr q e a) := fun a =>
    (map_add (hookRelabel q e hp Ψ) _ _).trans (congrArg₂ (· + ·) (hK a) (hJ a))
  rw [Cohomology.MatterCurrents.q, Cohomology.MatterCurrents.q, map_smul, map_sum, ← (posCongr q e).sum_comp]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [VertexAlgHom.map_prod, map_add (hookRelabel q e hp Ψ), hK, ht, hc]

/-- **The isomorphism of the complexes commutes with the BRST operators.** -/
theorem hookRelabel_Q (v : HookComplex p' q Ψ) :
    hookRelabel q e hp Ψ ((hookMatter p' q Ψ).Q v) = (hookMatter p q Ψ).Q (hookRelabel q e hp Ψ v) := by
  rw [Cohomology.MatterCurrents.Q, VertexAlgHom.map_prod, hookRelabel_q]
  rfl

end Complex

/-! ### The affine algebra of `𝔭` -/

section Neg

/-- **The isomorphism of the affine algebras of `𝔭`** that belongs to a bijection of the indices. -/
def negRelabel : VertexAlgHom K (NegAlgebra p' q Ψ) (NegAlgebra p q Ψ) := (isReindexing_negOPE q e hp Ψ).hom

/-- The homomorphism of the affine algebras of `𝔭` is bijective. -/
theorem negRelabel_bijective : Function.Bijective (negRelabel q e hp Ψ) :=
  (isReindexing_negOPE q e hp Ψ).hom_bijective

/-- The images of the generators are the corresponding generators. -/
theorem negRelabel_gen (x : Neg I' q) : negRelabel q e hp Ψ (Voa.gen _ x) = Voa.gen _ (negCongr q e x) :=
  (isReindexing_negOPE q e hp Ψ).hom_gen x

/-- **The images of the hatted currents** `Ê_rs` are the hatted currents of the corresponding rows. -/
theorem negRelabel_neg (r s : Row n I') :
    negRelabel q e hp Ψ (neg p' q Ψ r s) = neg p q Ψ (rowCongr n e r) (rowCongr n e s) := by
  have hd := deg_rowCongr q e (r, s)
  by_cases h : deg q (r, s) ≤ 0
  · rw [neg, neg, dite_eq_left h, dite_eq_left (hd.trans_le h), negRelabel_gen]
    rfl
  · rw [neg, neg, dite_eq_right h, dite_eq_right fun h' => h (hd.symm.trans_le h'), map_zero]

/-- The images of the currents of `𝔤𝔩(M|L)` are the currents of the corresponding matrix units. -/
theorem negRelabel_innerCurr (x : I' × I') :
    negRelabel q e hp Ψ (innerCurr p' q Ψ x) = innerCurr p q Ψ (e x.1, e x.2) := negRelabel_neg q e hp Ψ _ _

/-- The homomorphisms from the affine algebras of `𝔭` to the complexes correspond to each other. -/
theorem hookRelabel_toComplex (v : NegAlgebra p' q Ψ) :
    hookRelabel q e hp Ψ (toComplex p' q Ψ v) = toComplex p q Ψ (negRelabel q e hp Ψ v) := by
  have h : (hookRelabel q e hp Ψ).comp (toComplex p' q Ψ) = (toComplex p q Ψ).comp (negRelabel q e hp Ψ) :=
    Voa.hom_ext fun x => by
      change hookRelabel q e hp Ψ (toComplex p' q Ψ (Voa.gen _ x)) = toComplex p q Ψ (negRelabel q e hp Ψ (Voa.gen _ x))
      rw [negRelabel_gen, toComplex, toComplex, HasOPE.lift_gen, HasOPE.lift_gen, hookRelabel_hat]
      rfl
  exact DFunLike.congr_fun h v

/-- **The isomorphism maps the closed vectors onto the closed vectors.** -/
theorem negRelabel_mem_hookClosed_iff {v : NegAlgebra p' q Ψ} :
    negRelabel q e hp Ψ v ∈ (hookClosed p q Ψ).carrier ↔ v ∈ (hookClosed p' q Ψ).carrier := by
  rw [mem_hookClosed, mem_hookClosed, ← hookRelabel_toComplex, ← hookRelabel_Q]
  exact (injective_iff_map_eq_zero' _).mp (hookRelabel_bijective q e hp Ψ).1 _

/-- **The isomorphism maps the coset onto the coset.** -/
theorem negRelabel_mem_hookCoset_iff {v : NegAlgebra p' q Ψ} :
    negRelabel q e hp Ψ v ∈ (hookCoset p q Ψ).carrier ↔ v ∈ (hookCoset p' q Ψ).carrier := by
  refine and_congr (negRelabel_mem_hookClosed_iff q e hp Ψ) ?_
  change _ ∈ (commutant K _).carrier ↔ _ ∈ (commutant K _).carrier
  rw [mem_commutant, mem_commutant, ← (e.prodCongr e).forall_congr_right]
  refine forall_congr' fun x => forall_congr' fun m => ?_
  rw [← (injective_iff_map_eq_zero' _).mp (negRelabel_bijective q e hp Ψ).1, VertexAlgHom.map_prod,
    negRelabel_innerCurr]
  rfl

/-- **The isomorphism of the cosets**, as a homomorphism: the restriction of the isomorphism of the affine algebras of
`𝔭`. It is bijective (`hookCosetRelabelHom_bijective`). -/
def hookCosetRelabelHom : VertexAlgHom K (hookCoset p' q Ψ).carrier (hookCoset p q Ψ).carrier :=
  Cohomology.subalgebraHom (negRelabel q e hp Ψ) fun _ => (negRelabel_mem_hookCoset_iff q e hp Ψ).mpr

/-- The homomorphism of the cosets is bijective. -/
theorem hookCosetRelabelHom_bijective : Function.Bijective (hookCosetRelabelHom q e hp Ψ) := by
  refine ⟨fun v w h => Subtype.ext ((negRelabel_bijective q e hp Ψ).1 (congrArg Subtype.val h)), fun w => ?_⟩
  obtain ⟨v, hv⟩ := (negRelabel_bijective q e hp Ψ).2 w.1
  exact ⟨⟨v, (negRelabel_mem_hookCoset_iff q e hp Ψ).mp (hv ▸ w.2)⟩, Subtype.ext hv⟩

end Neg

/-! ### The fields `J`, `T`, `V` -/

section Fields

section Triples

variable {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]
include hp

omit [DecidableEq I] [DecidableEq I'] in
/-- The fields `J`, `T`, `V` for currents of `𝔤𝔩(M+1|L)` do not depend on the names of the indices. -/
theorem blockTriple_comp_equiv (F : Option I × Option I → W) :
    blockTriple p' Ψ (fun x => F (x.1.map e, x.2.map e)) = blockTriple p Ψ F := by
  funext i
  fin_cases i
  · refine congrArg ((Ψ * (Ψ - 1))⁻¹ • ·) ?_
    simp only [oneJ', Option.map_some, Option.map_none, ← e.sum_comp]
  · refine congrArg ((2 * (Ψ * (Ψ - 1)))⁻¹ • ·) ?_
    simp only [oneT', Option.map_some, Option.map_none, ← e.sum_comp, sdim_comp_equiv K e hp, sg, hp]
  · refine congrArg ((12 * (Ψ * (Ψ - 1)))⁻¹ • ·) ?_
    simp only [oneV', Option.map_some, Option.map_none, ← e.sum_comp, sdim_comp_equiv K e hp, sg, hp]

omit [DecidableEq I] [DecidableEq I'] in
/-- The triple of a column does not depend on the names of the indices. -/
private theorem tripleOf_comp_equiv (G : Row n I → Row n I → W) (i : ℕ) :
    tripleOf p' q Ψ (fun r s => G (rowCongr n e r) (rowCongr n e s)) i = tripleOf p q Ψ G i := by
  have h : ∀ o : Option I', rowCongr n e (blockRow q o) = blockRow q (o.map e) := by rintro (_ | a) <;> rfl
  unfold tripleOf
  split_ifs
  · simp only [h]
    exact blockTriple_comp_equiv e hp Ψ fun x => G (blockRow q x.1) (blockRow q x.2)
  · rfl
  · rfl

end Triples

/-- The image of the sum of the triples of the columns. -/
private theorem negRelabel_columnsTriple (m : ℕ) (i : Fin 3) :
    negRelabel q e hp Ψ (columnsTriple p' q Ψ m i) = columnsTriple p q Ψ m i := by
  have h : columnLevel p' q Ψ = columnLevel p q Ψ := funext fun j => by
    rw [columnLevel, columnLevel, sdim_comp_equiv K e hp]
  rw [map_columnsTriple, h, columnsTriple]
  refine congrArg (fun t => joinAll _ _ t m i) (funext fun j => ?_)
  simp only [negRelabel_neg]
  exact tripleOf_comp_equiv q e hp Ψ (neg p q Ψ) j

/-- The images of the currents of two rows of the block. -/
private theorem negRelabel_entC (i j : ℕ) : negRelabel q e hp Ψ (entC p' q Ψ i j) = entC p q Ψ i j := by
  unfold entC
  split_ifs
  · exact negRelabel_neg q e hp Ψ _ _
  · exact map_zero _

/-- The images of the currents `Ê_ia` for a row `i` of the block. -/
private theorem negRelabel_entR (i : ℕ) (a : I') : negRelabel q e hp Ψ (entR p' q Ψ i a) = entR p q Ψ i (e a) := by
  unfold entR
  split_ifs
  · exact negRelabel_neg q e hp Ψ _ _
  · exact map_zero _

/-- The images of the currents `Ê_ai` for a row `i` of the block. -/
private theorem negRelabel_entL (a : I') (i : ℕ) : negRelabel q e hp Ψ (entL p' q Ψ a i) = entL p q Ψ (e a) i := by
  unfold entL
  split_ifs
  · exact negRelabel_neg q e hp Ψ _ _
  · exact map_zero _

/-- **The isomorphism maps the fields `J`, `T`, `V` to the fields `J`, `T`, `V`.** -/
theorem negRelabel_hookField (i : Fin 3) : negRelabel q e hp Ψ (hookField p' q Ψ i) = hookField p q Ψ i := by
  refine (map_add (negRelabel q e hp Ψ) _ _).trans (congrArg₂ (· + ·) (negRelabel_columnsTriple q e hp Ψ n i) ?_)
  fin_cases i
  · exact map_zero _
  · change negRelabel q e hp Ψ (liftT p' q Ψ) = liftT p q Ψ
    simp only [liftT, map_smul, map_sum, negRelabel_entC]
  · change negRelabel q e hp Ψ (liftV p' q Ψ) = liftV p q Ψ
    have h : ∀ (c : Prop) [Decidable c] (v : NegAlgebra p' q Ψ), negRelabel q e hp Ψ (if c then 0 else v) =
        if c then 0 else negRelabel q e hp Ψ v := fun c _ v => by split_ifs <;> simp
    simp only [liftV, liftCoeff, map_smul, map_add, map_sub, map_sum, VertexAlgHom.map_prod, VertexAlgHom.map_T, h,
      negRelabel_entC, negRelabel_entR, negRelabel_entL, sdim_comp_equiv K e hp, hp, ← e.sum_comp]

end Fields

/-! ### The homomorphisms from `W_{1+∞}` -/

section HookHom

omit [Algebra ℚ K] [DecidableEq I] [DecidableEq I'] in
include e hp in
/-- The levels of the two cosets are equal. -/
theorem hookLevel_comp_equiv : hookLevel p' n Ψ = hookLevel p n Ψ := by
  rw [hookLevel, hookLevel, sdim_comp_equiv K e hp]

omit [DecidableEq I] [DecidableEq I'] in
include e hp in
/-- The boxes of the two cosets are equal. -/
theorem hookBox_comp_equiv : hookBox p' n = hookBox p n := by
  rw [hookBox, hookBox, evenCount_comp_equiv e hp, oddCount_comp_equiv e hp]

variable {q Ψ} {ψ : K} {φ' : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p' q Ψ).carrier}
  {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}

/-- There is at most one homomorphism from `W_{1+∞}` to the coset that maps `J`, `T`, `V` to the explicit fields. -/
theorem hookHom_unique {φ₁ φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
    (h₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i)
    (h₂ : ∀ i, (φ₂ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) : φ₁ = φ₂ :=
  have h : ∀ i, φ₁ (W1Inf.lowSpin 1 (-Ψ) ψ i) = φ₂ (W1Inf.lowSpin 1 (-Ψ) ψ i) := fun i =>
    Subtype.ext ((h₁ i).trans (h₂ i).symm)
  hom_ext_JTV (h 0) (h 1) (h 2)

/-- **The homomorphisms from `W_{1+∞}` to the two cosets** correspond to each other under the isomorphism of the
cosets. -/
theorem negRelabel_hookHom (h' : ∀ i, (φ' (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p' q Ψ i)
    (h : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) (c : W1Inf K 1 (-Ψ) ψ) :
    negRelabel q e hp Ψ (φ' c).1 = (φ c).1 :=
  congrArg Subtype.val (DFunLike.congr_fun (hookHom_unique (φ₁ := (hookCosetRelabelHom q e hp Ψ).comp φ') (φ₂ := φ)
    (fun i => (congrArg (negRelabel q e hp Ψ) (h' i)).trans (negRelabel_hookField q e hp Ψ i)) h) c)

include e hp in
/-- A homomorphism from `W_{1+∞}` to the coset for the set of indices `I` that maps `J`, `T`, `V` to the explicit fields
defines one to the coset for the set of indices `I'`. Here `Ψ` is arbitrary. -/
theorem exists_hookHom_relabel (h : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) :
    ∃ φ' : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p' q Ψ).carrier,
      ∀ i, (φ' (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p' q Ψ i := by
  have hb := hookCosetRelabelHom_bijective q e hp Ψ
  refine ⟨(Cohomology.inverseHom (hookCosetRelabelHom q e hp Ψ) hb).comp φ, fun i => ?_⟩
  refine (negRelabel_bijective q e hp Ψ).1 ?_
  exact (congrArg Subtype.val (Cohomology.apply_inverseHom (hookCosetRelabelHom q e hp Ψ) hb _)).trans
    ((h i).trans (negRelabel_hookField q e hp Ψ i).symm)

/-- **The coset of the reduction is a quotient of `W_{1+∞}`, for an arbitrary finite set of indices.** For irrational
`Ψ` there is a homomorphism from `W_{1+∞}(1, -Ψ)` of the level `ψ = n/Ψ - (M - L)/(Ψ(Ψ - 1))` to the coset that maps
`J`, `T`, `V` to the explicit fields. It is surjective, and its kernel is the ideal of the box `(L, M, M + n)`. (The
condition `hε` follows from the irrationality of `Ψ`. It occurs in the definition of the ideal.) -/
theorem exists_hookHom (p : I → Parity) (q : Fin n) (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)
    (hε : LinearIndependent ℚ ![(1 : K), -Ψ]) (hψ : ψ = hookLevel p n Ψ) :
    ∃ φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier,
      (∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) ∧
        LinearMap.ker φ.toLinearMap = boxIdeal hε ψ (hookBox p n) ∧ Function.Surjective φ := by
  let e := (Fintype.equivFin I).symm
  have hp : ∀ a, (p ∘ e) a = p (e a) := fun _ => rfl
  obtain rfl : ψ = hookLevel (p ∘ e) n Ψ := hψ.trans (hookLevel_comp_equiv e hp Ψ).symm
  obtain ⟨φ, h1, h2, h3⟩ := exists_hook_hom (p ∘ e) q hΨ hε
  refine ⟨(hookCosetRelabelHom q e hp Ψ).comp φ, fun i => ?_, ?_, (hookCosetRelabelHom_bijective q e hp Ψ).2.comp h3⟩
  · exact (congrArg (negRelabel q e hp Ψ) (h1 i)).trans (negRelabel_hookField q e hp Ψ i)
  · rw [← hookBox_comp_equiv e hp, ← h2]
    ext c
    exact (injective_iff_map_eq_zero' _).mp (hookCosetRelabelHom_bijective q e hp Ψ).1 (φ c)

end HookHom

end W1Infinity.BRST.Hook
