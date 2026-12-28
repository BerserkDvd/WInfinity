module

public import W1Infinity.BRST.CoproductHom
public import W1Infinity.BRST.Hook.ColumnProjection
public import W1Infinity.BRST.Hook.ColumnTriples
public import W1Infinity.BRST.Hook.Reduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import W1Infinity.BRST.CosetQuotients

/-!
# The Miura map for the Drinfeld–Sokolov reduction

Let `p` be the parities of `M` even and `L` odd indices, let `n ≥ 1`, and let `𝔭` be the subalgebra of `𝔤𝔩(M+n|L)`
that is spanned by the matrix units of degree `≤ 0`. The fields `J`, `T`, `V` of the reduction are explicit elements
`hookField p q Ψ i` of the affine algebra of `𝔭`. This file compares them with the fields `J`, `T`, `V` of `W_{1+∞}` for
`ε₁ = 1`, `ε₂ = -Ψ`. For the quantum Miura map of a reduction see J. de Boer and T. Tjin, arXiv:hep-th/9302006, (2.20).

* `exists_miura`: for irrational `Ψ` there are a vertex superalgebra `A`, a homomorphism `r` from the affine algebra of
  `𝔭` to `A`, and a homomorphism `f : W_{1+∞} → A`, such that `r(J) = f(J)`, `r(T) = f(T)`, `r(V) = f(V)`. The kernel of
  `f` is the ideal of the box `(L, M, M + n)`.
* `exists_miura_of_hom`: the same statement for every finite set of indices, if a homomorphism from `W_{1+∞}` to
  `V^Ψ(𝔤𝔩(M+1|L))` is given that maps `J`, `T`, `V` to `oneJ`, `oneT`, `oneV` and whose kernel is the ideal of the box
  `(L, M, M + 1)`. This is the case `n = 1`, which is proved independently of the reduction.

*Construction.* The algebra `A` has one tensor factor for every column. For the column `q` it is the affine algebra
`V^Ψ(𝔤𝔩(M+1|L))`, and for every other column it is the algebra of one free boson of level `1/Ψ`. The last column is
the first factor:

    A = C_{n-1} ⊗ (C_{n-2} ⊗ (⋯ ⊗ C_0)).

The homomorphism `r` is the Miura map. It is the projection of `𝔭` to its columns: it maps the currents `Ê_rs` with
`col r ≠ col s` to zero, and the other ones to the currents of the tensor factor of their column. The homomorphism `f`
is the iterated coproduct of `W_{1+∞}`, followed by the tensor product of homomorphisms `W_{1+∞} → C_i`.

*Proof.* By induction on `m` one constructs these data for the columns `0, …, m-1` (`IsRealizationOn`). For one
column, the homomorphism to `C_i` is the realization in one boson, whose kernel is the ideal of the box `(0, 0, 1)`,
or the given homomorphism for `n = 1`, whose kernel is the ideal of `(L, M, M + 1)`. In the step from `m` to `m + 1`
the levels and the boxes are added (`ker_superTensorHom_coprod`), and the images of `J`, `T`, `V` are given by the
coproduct formula (`superTensorHom_coprod_lowSpin`). This is the formula in the definition of `hookField`. The
additional terms of `T` and `V` contain currents of negative degree, so `r` maps them to zero (`map_hookField`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE LevelLimit W1Inf W1Infinity.Fock Miura
open W1Infinity.VOA.CosetInvariants (tensorInlHom tensorInrHom)
open scoped TensorProduct

universe u

variable {K : Type u} [Field K] [Algebra ℚ K]

namespace Miura

/-! ### The coproduct -/

/-- **The images of `J`, `T`, `V` under `(f ⊗ g)Δ`** are the sum, in the sense of the coproduct formula, of the images
under `f` in the first factor and of the images under `g` in the second factor. -/
theorem superTensorHom_coprod_lowSpin {ε₁ ε₂ ψ χ : K} {A B : Type*} [AddCommGroup A] [Module K A]
    [VertexSuperAlgebra K A] [AddCommGroup B] [Module K B] [VertexSuperAlgebra K B]
    (f : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) A) (g : VertexAlgHom K (W1Inf K ε₁ ε₂ χ) B) (i : Fin 3) :
    superTensorHom f g (coprod ε₁ ε₂ ψ χ (W1Inf.lowSpin ε₁ ε₂ (ψ + χ) i)) = join (sigma₃ ε₁ ε₂) ψ χ
      (fun j => tensorInlHom (𝕜 := K) (W := B) (f (W1Inf.lowSpin ε₁ ε₂ ψ j)))
      (fun j => tensorInrHom (𝕜 := K) (V := A) (g (W1Inf.lowSpin ε₁ ε₂ χ j))) i := by
  have h : ∀ a b, prod (𝕜 := K) (-1) (tensorInlHom (𝕜 := K) (W := B) a) (tensorInrHom (𝕜 := K) (V := A) b) =
      a ⊗ₜ[K] b := fun a b => by
    rw [CosetInvariants.tensorInlHom_apply, CosetInvariants.tensorInrHom_apply,
      CosetInvariants.tensor_prod_vac_right_tmul, prod_vac_neg_one]
  have hl : ∀ a : A, T (𝕜 := K) (tensorInlHom (𝕜 := K) (W := B) a) = tensorInlHom (𝕜 := K) (T (𝕜 := K) a) := fun a =>
    (VertexAlgHom.map_T _ a).symm
  have hr : ∀ b : B, T (𝕜 := K) (tensorInrHom (𝕜 := K) (V := A) b) = tensorInrHom (𝕜 := K) (T (𝕜 := K) b) := fun b =>
    (VertexAlgHom.map_T _ b).symm
  fin_cases i
  · exact superTensorHom_coprod_J f g
  · refine (superTensorHom_coprod_stress f g).trans ?_
    simp only [join, hl, hr]
    rfl
  · refine (superTensorHom_coprod_spin3 f g).trans ?_
    simp only [join, hl, hr, h]
    rfl

/-! ### Realizations of a set of columns -/

section Realization

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity) (q : Fin n) {Ψ : K}
  (hε : LinearIndependent ℚ ![(1 : K), -Ψ])

/-- **A realization of a set `S` of columns** in a vertex superalgebra `A`. It consists of fields `G r s` in `A`,
which are the images of the hatted currents, and of a homomorphism `f` from `W_{1+∞}` to `A` with the kernel `I_b`,
the ideal of the box `b`. The vectors `t 0`, `t 1`, `t 2` are the images of `J`, `T`, `V`. -/
private structure IsRealizationOn {A : Type u} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] (S : Finset ℕ)
    {χ : K} (b : Box) (G : Row n I → Row n I → A) (f : VertexAlgHom K (W1Inf K 1 (-Ψ) χ) A) (t : Fin 3 → A) :
    Prop where
  /-- The fields have the operator products of `𝔭`, with the form of the columns in `S`. -/
  hasOPE : HasOPE (columnOPE p q Ψ S) fun x : Neg I q => G x.1.1 x.1.2
  /-- The field `G r s` is zero unless `r` and `s` are rows in the same column, and this column belongs to `S`. -/
  eq_zero : ∀ r s, ¬ (col q r = col q s ∧ (col q r : ℕ) ∈ S) → G r s = 0
  /-- The kernel of `f` is the ideal of the box `b`. -/
  ker : LinearMap.ker f.toLinearMap = boxIdeal hε χ b
  /-- The images of `J`, `T`, `V`. -/
  lowSpin : ∀ j, f (W1Inf.lowSpin 1 (-Ψ) χ j) = t j

/-- The box of a column: `(L, M, M + 1)` for the column `q` and `(0, 0, 1)` for the other columns. -/
private def columnBox (i : ℕ) : Box := if i = q then oneBox p else ![0, 0, 1]

omit [Fintype I] [DecidableEq I] in
/-- the family of a column is zero for rows in other columns -/
private theorem columnFamily_eq_zero {W J : Type*} [AddCommGroup W] {i : Fin n} {e : Row n I → J} {F : J × J → W}
    (r s : Row n I) (h : ¬ (col q r = col q s ∧ (col q r : ℕ) ∈ ({(i : ℕ)} : Finset ℕ))) :
    columnFamily q i e F r s = 0 :=
  ite_eq_right fun e => h ⟨e.1.trans e.2.symm, Finset.mem_singleton.mpr (congrArg Fin.val e.1)⟩

include hε in
/-- **A column that contains no rows of `I`** is realized by one free boson. -/
private theorem exists_boson_column (h0 : Ψ ≠ 0) {i : Fin n} (hi : i ≠ q) :
    ∃ (G : Row n I → Row n I → MultiHeisenbergVOA K 1 Ψ⁻¹)
      (f : VertexAlgHom K (W1Inf K 1 (-Ψ) Ψ⁻¹) (MultiHeisenbergVOA K 1 Ψ⁻¹)),
      IsRealizationOn p q hε {(i : ℕ)} ![0, 0, 1] G f (tripleOf p q Ψ G i) := by
  obtain ⟨f, hJ, hT, hV, hk⟩ := exists_boson_hom hε
  set j : MultiHeisenbergVOA K 1 Ψ⁻¹ := MultiHeisenbergVOA.J 0 with hj
  -- the column contains only the row `i` of the block
  have hrow : ∀ r : Row n I, col q r = i → r = .inl i := fun r hr => by
    rcases r with k | a
    · exact congrArg _ hr
    · exact absurd hr.symm hi
  have hF : HasOPE (glOPE (fun _ : Unit => Parity.even) (Ψ - columnDim p q i) 1) fun _ => -Ψ • j := by
    rw [columnDim, ite_eq_right hi]
    refine ⟨fun x => VertexAlgebra.proj_even_eq _, fun x y => ?_, fun x y => ?_, fun x y m hm => ?_⟩
    · rw [map_smul, map_smul, LinearMap.smul_apply, MultiHeisenbergVOA.J_prod_zero, smul_zero, smul_zero]
      change _ = Finsupp.linearCombination K _ (glBracket _ x y) + (0 : K) • _
      rw [linComb_glBracket]
      simp
    · have h1 := MultiHeisenbergVOA.J_prod_one (𝕜 := K) (κ := Ψ⁻¹) (0 : Fin 1) 0
      rw [ite_eq_left rfl] at h1
      rw [map_smul, map_smul, LinearMap.smul_apply, h1, smul_smul, smul_smul]
      congr 1
      simp only [glOPE, strForm, strace, and_self, ite_true, sgn_even, mul_one, sub_add_cancel]
      field_simp
    · rw [map_smul, map_smul, LinearMap.smul_apply, MultiHeisenbergVOA.J_prod_ge_two 0 0 hm, smul_zero, smul_zero]
  refine ⟨columnFamily q i (fun _ => ()) fun _ => -Ψ • j, f, columnFamily_hasOPE p q Ψ
    (fun r s hr hs _ => (hrow r hr).trans (hrow s hs).symm) (fun r hr => by rw [hrow r hr]; rfl) hF,
    columnFamily_eq_zero q, hk, fun k => ?_⟩
  have h1 : -Ψ⁻¹ * -Ψ = 1 := by rw [neg_mul_neg, inv_mul_cancel₀ h0]
  rw [tripleOf, ite_eq_right fun e => hi (Fin.ext e), dite_eq_left i.2, columnFamily, ite_eq_left ⟨rfl, rfl⟩,
    smul_smul, h1, one_smul]
  fin_cases k
  · exact hJ
  · refine hT.trans (congrArg (· • _) ?_)
    rw [oneHalf, map_div₀, map_one, map_ofNat]; ring
  · refine hV.trans (congrArg (· • _) ?_)
    rw [map_div₀, map_one, map_ofNat]; ring

/-- **The column `q`** is realized in the affine algebra of `𝔤𝔩(M+1|L)`, if there is a homomorphism `φ` from `W_{1+∞}`
to this algebra with the values `oneJ`, `oneT`, `oneV`, whose kernel is the ideal of the box `(L, M, M + 1)`. -/
private theorem exists_block_column {χ : K} (φ : VertexAlgHom K (W1Inf K 1 (-Ψ) χ) (VGl (oneParity p) Ψ))
    (hφ : ∀ i, φ (W1Inf.lowSpin 1 (-Ψ) χ i) = ![oneJ p Ψ, oneT p Ψ, oneV p Ψ] i)
    (hk : LinearMap.ker φ.toLinearMap = boxIdeal hε χ (oneBox p)) :
    ∃ G : Row n I → Row n I → VGl (oneParity p) Ψ,
      IsRealizationOn p q hε {(q : ℕ)} (oneBox p) G φ (tripleOf p q Ψ G q) := by
  let F := curr (oneParity p) (Ψ - sdim K (oneParity p)) 1
  let e : Row n I → Option I := Sum.elim (fun _ => none) some
  have hd : columnDim (K := K) p q q = sdim K (oneParity p) := by
    rw [columnDim, ite_eq_left rfl, sdim_oneParity]
  have hF : HasOPE (glOPE (oneParity p) (Ψ - columnDim p q q) 1) F := by
    rw [hd]; exact gen_hasOPE _
  refine ⟨columnFamily q q e F, columnFamily_hasOPE p q Ψ (fun r s hr hs hrs => ?_) (fun r _ => ?_) hF,
    columnFamily_eq_zero q, hk, fun i => (hφ i).trans ?_⟩
  · -- the column contains the row `q` of the block and the rows of `I`
    rcases r with k | a <;> rcases s with l | b
    · exact congrArg _ (Eq.trans hr hs.symm)
    · exact absurd hrs (by simp [e])
    · exact absurd hrs (by simp [e])
    · exact congrArg _ (Option.some_injective _ hrs)
  · rcases r with k | a <;> rfl
  · have h : (fun x : Option I × Option I => columnFamily q q e F (blockRow q x.1) (blockRow q x.2)) = F := by
      funext ⟨a, b⟩
      cases a <;> cases b <;> exact ite_eq_left ⟨rfl, rfl⟩
    rw [tripleOf, ite_eq_left rfl, h]
    fin_cases i <;> rfl

/-- **The sum of the columns.** Every column has a realization, and realizations can be added: if `(G, f)` is a
realization of the columns `0, …, m-1` and `(F, g)` is a realization of the column `m`, then the fields
`F r s ⊗ 1 + 1 ⊗ G r s` and the homomorphism `(g ⊗ f)Δ` are a realization of the columns `0, …, m`. -/
private theorem exists_columns (h0 : Ψ ≠ 0) {ψ : K} (hψ : ψ = columnLevel p q Ψ q)
    (φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (VGl (oneParity p) Ψ))
    (hφ : ∀ i, φ (W1Inf.lowSpin 1 (-Ψ) ψ i) = ![oneJ p Ψ, oneT p Ψ, oneV p Ψ] i)
    (hk : LinearMap.ker φ.toLinearMap = boxIdeal hε ψ (oneBox p)) : ∀ m, 1 ≤ m → m ≤ n → ∀ (χ : K) (b : Box),
      χ = ∑ i ∈ Finset.range m, columnLevel p q Ψ i → b = ∑ i ∈ Finset.range m, columnBox p q i →
      ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module K A) (_ : VertexSuperAlgebra K A) (G : Row n I → Row n I → A)
        (f : VertexAlgHom K (W1Inf K 1 (-Ψ) χ) A), IsRealizationOn p q hε (Finset.range m) b G f
          (joinAll (-(Ψ * (Ψ - 1))) (columnLevel p q Ψ) (tripleOf p q Ψ G) m) := by
  subst hψ
  -- the realization of one column
  have h1 : ∀ i : Fin n, ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module K A) (_ : VertexSuperAlgebra K A)
      (G : Row n I → Row n I → A) (f : VertexAlgHom K (W1Inf K 1 (-Ψ) (columnLevel p q Ψ i)) A),
        IsRealizationOn p q hε {(i : ℕ)} (columnBox p q i) G f (tripleOf p q Ψ G i) := fun i => by
    by_cases hi : i = q
    · subst hi
      obtain ⟨G, hG⟩ := exists_block_column p i hε φ hφ hk
      rw [columnBox, ite_eq_left rfl]
      exact ⟨_, _, _, _, G, φ, hG⟩
    · have hi' : ¬ (i : ℕ) = q := fun e => hi (Fin.ext e)
      obtain ⟨G, f, hG⟩ := exists_boson_column p q hε h0 hi
      rw [columnBox, columnLevel, ite_eq_right hi', ite_eq_right hi']
      exact ⟨_, _, _, _, G, f, hG⟩
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rintro hn _ _ rfl rfl
    obtain ⟨A, _, _, _, G, f, hG⟩ := h1 ⟨0, hn⟩
    rw [Finset.sum_range_one, Finset.sum_range_one]
    refine ⟨A, _, _, _, G, f, hG.hasOPE, hG.eq_zero, hG.ker, fun j => (hG.lowSpin j).trans ?_⟩
    fin_cases j <;> simp [joinAll, join]
  | succ m hm ih =>
    intro hn χ b hχ hb
    obtain ⟨A, _, _, _, G, f, hG⟩ := ih (Nat.le_of_succ_le hn) _ _ rfl rfl
    obtain ⟨C, _, _, _, F, g, hF⟩ := h1 ⟨m, hn⟩
    rw [Finset.sum_range_succ_comm] at hχ hb
    subst hχ hb
    have hdisj : Disjoint {m} (Finset.range m) := Finset.disjoint_singleton_left.mpr Finset.notMem_range_self
    have hS : Finset.range (m + 1) = {m} ∪ Finset.range m := by rw [Finset.range_add_one, Finset.insert_eq]
    have hs : sigma₃ (1 : K) (-Ψ) = -(Ψ * (Ψ - 1)) := by unfold sigma₃ eps₃; ring
    refine ⟨C ⊗[K] A, inferInstance, inferInstance, inferInstance,
      fun r s => F r s ⊗ₜ vac (𝕜 := K) + vac (𝕜 := K) ⊗ₜ G r s, (superTensorHom g f).comp (coprod 1 (-Ψ) _ _), ?_,
      fun r s hrs => ?_, ker_superTensorHom_coprod hε hF.ker hG.ker, fun j => ?_⟩
    · rw [hS]
      exact hasOPE_union p q Ψ hdisj hF.hasOPE hG.hasOPE
    · rw [hF.eq_zero r s fun e => hrs ⟨e.1, hS ▸ Finset.mem_union_left _ e.2⟩,
        hG.eq_zero r s fun e => hrs ⟨e.1, hS ▸ Finset.mem_union_right _ e.2⟩, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, add_zero]
    · refine (superTensorHom_coprod_lowSpin g f j).trans ?_
      rw [hs, joinAll]
      refine congrArg₂ (fun t t' => join (-(Ψ * (Ψ - 1))) _ _ t t' j) ?_ ?_
      · -- in the column `m` only the first factor contributes
        rw [tripleOf_congr p q Ψ (G' := fun r s => tensorInlHom (𝕜 := K) (W := A) (F r s)) fun r s hr _ => by
          rw [hG.eq_zero r s fun e => (Finset.mem_range.mp e.2).ne hr, TensorProduct.tmul_zero, add_zero]
          rfl]
        exact funext fun i => (congrArg _ (hF.lowSpin i)).trans (map_tripleOf p q Ψ _ F m i)
      · -- in the columns `i < m` only the second factor contributes
        rw [joinAll_congr (t' := tripleOf p q Ψ fun r s => tensorInrHom (𝕜 := K) (V := C) (G r s)) fun i hi =>
          tripleOf_congr p q Ψ fun r s hr _ => by
            rw [hF.eq_zero r s fun e => hi.ne (hr.symm.trans (Finset.mem_singleton.mp e.2)), TensorProduct.zero_tmul,
              zero_add]
            rfl]
        refine funext fun i => (congrArg _ (hG.lowSpin i)).trans ((map_joinAll _ _ _ _ m i).trans ?_)
        exact congrArg (fun t => joinAll _ _ t m i) (funext fun k => funext (map_tripleOf p q Ψ _ G k))

/-! ### The additional terms -/

omit hε in
/-- **The image of `J`, `T`, `V` under a projection to the columns.** Let `f` be a homomorphism from the affine
algebra of `𝔭` that maps all currents `Ê_rs` with `col r ≠ col s` to zero. Then the images of `J`, `T`, `V` are the
sums of the triples of the columns. The reason is that the additional terms in `T` and `V` contain currents of negative
degree. -/
private theorem map_hookField {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]
    (f : VertexAlgHom K (NegAlgebra p q Ψ) W) (hf : ∀ r s, col q r ≠ col q s → f (neg p q Ψ r s) = 0) (i : Fin 3) :
    f (hookField p q Ψ i) =
      joinAll (-(Ψ * (Ψ - 1))) (columnLevel p q Ψ) (tripleOf p q Ψ fun r s => f (neg p q Ψ r s)) n i := by
  have hC : ∀ i j : ℕ, i ≠ j → f (entC p q Ψ i j) = 0 := fun i j hij => by
    unfold entC
    split_ifs with h
    · exact hf _ _ fun e => hij (congrArg Fin.val e)
    · exact map_zero f
  have hR : ∀ (i : ℕ) (a : I), i ≠ q → f (entR p q Ψ i a) = 0 := fun i a hi => by
    unfold entR
    split_ifs with h
    · exact hf _ _ fun e => hi (congrArg Fin.val e)
    · exact map_zero f
  have hL : ∀ (a : I) (i : ℕ), i ≠ q → f (entL p q Ψ a i) = 0 := fun a i hi => by
    unfold entL
    split_ifs with h
    · exact hf _ _ fun e => hi (congrArg Fin.val e).symm
    · exact map_zero f
  have hT : f (liftT p q Ψ) = 0 := by
    rw [liftT, map_smul, map_sum, Finset.sum_eq_zero fun i _ => hC _ _ (Nat.succ_ne_self i), smul_zero]
  have hV : f (liftV p q Ψ) = 0 := by
    have h1 : ∀ i : ℕ, f (entC p q Ψ (i + 1) i) = 0 := fun i => hC _ _ (Nat.succ_ne_self i)
    have h2 : ∀ i : ℕ, f (entC p q Ψ (i + 2) i) = 0 := fun i => hC _ _ (by omega)
    have h3 : ∀ a, f (if (q : ℕ) = 0 then 0 else prod (𝕜 := K) (-1) (entR p q Ψ q a) (entL p q Ψ a (q - 1))) = 0 :=
      fun a => by
        split_ifs with h
        · exact map_zero f
        · rw [f.map_prod, hL a _ (by omega), map_zero]
    simp only [liftV, map_smul, map_add, map_sub, map_sum, f.map_prod, f.map_T, h1, h2, h3, hR _ _ (Nat.succ_ne_self _),
      map_zero, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero, add_zero, sub_zero]
  rw [← map_columnsTriple]
  change f (columnsTriple p q Ψ n i + ![0, liftT p q Ψ, liftV p q Ψ] i) = _
  rw [map_add, add_eq_left]
  fin_cases i
  exacts [map_zero f, hT, hV]

/-! ### The box -/

omit [DecidableEq I] in
/-- The sum of the boxes of the columns. -/
private theorem sum_columnBox : ∑ i ∈ Finset.range n, columnBox p q i = hookBox p n := by
  have h : ∀ i, columnBox p q i = ![0, 0, 1] + if i = q then cosetBox p else 0 := fun i => by
    unfold columnBox
    split_ifs
    · funext k; fin_cases k <;> simp [oneBox, cosetBox, add_comm]
    · simp
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr q.2)]
  funext k
  fin_cases k <;> simp [cosetBox, hookBox, add_comm]

end Realization

end Miura

/-! ### The Miura map -/

/-- **The Miura map**, if the case `n = 1` is known. Let `φ` be a homomorphism from `W_{1+∞}(1, -Ψ)` to the affine
algebra of `𝔤𝔩(M+1|L)` with the values `oneJ`, `oneT`, `oneV`, whose kernel is the ideal of the box `(L, M, M + 1)`.
Then there are a homomorphism `r` from the affine algebra of `𝔭` to a vertex superalgebra `A`, which maps the currents
`Ê_rs` with `col r ≠ col s` to zero, and a homomorphism `f` from `W_{1+∞}(1, -Ψ)` to `A`, whose kernel is the ideal of
the box `(L, M, M + n)`, such that `r(J) = f(J)`, `r(T) = f(T)`, `r(V) = f(V)`. -/
theorem exists_miura_of_hom {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity) (q : Fin n) {Ψ : K}
    (hε : LinearIndependent ℚ ![(1 : K), -Ψ]) {ψ : K} (hψ : ψ = Ψ⁻¹ + -(sdim K p) / (Ψ * (Ψ - 1)))
    (φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (VGl (oneParity p) Ψ))
    (hφ : ∀ i, φ (W1Inf.lowSpin 1 (-Ψ) ψ i) = ![oneJ p Ψ, oneT p Ψ, oneV p Ψ] i)
    (hk : LinearMap.ker φ.toLinearMap = boxIdeal hε ψ (oneBox p)) :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module K A) (_ : VertexSuperAlgebra K A)
      (r : VertexAlgHom K (NegAlgebra p q Ψ) A) (f : VertexAlgHom K (W1Inf K 1 (-Ψ) (hookLevel p n Ψ)) A),
      (∀ i j, col q i ≠ col q j → r (neg p q Ψ i j) = 0) ∧
        LinearMap.ker f.toLinearMap = boxIdeal hε _ (hookBox p n) ∧
          ∀ i, r (hookField p q Ψ i) = f (W1Inf.lowSpin 1 (-Ψ) _ i) := by
  have h0 : Ψ ≠ 0 := neg_ne_zero.mp (hε.ne_zero 1)
  have hq : ψ = columnLevel p q Ψ q := by rw [hψ, columnLevel, ite_eq_left rfl, neg_div, ← sub_eq_add_neg]
  obtain ⟨A, _, _, _, G, f, h⟩ := exists_columns p q hε h0 hq φ hφ hk n (Nat.succ_le_of_lt (Nat.zero_lt_of_lt q.2))
    le_rfl (hookLevel p n Ψ) _ (by rw [sum_columnLevel, ite_eq_left q.2]; rfl) (sum_columnBox p q).symm
  have hG := hasOPE_negOPE p q Ψ h.hasOPE
  -- the homomorphism `r` maps the hatted current `Ê_ij` to the field `G i j`
  have hr : ∀ i j, hG.lift (neg p q Ψ i j) = G i j := fun i j => by
    by_cases hij : deg q (i, j) ≤ 0
    · rw [neg_eq_gen p q Ψ (z := (i, j)) hij]
      exact hG.lift_gen _
    · rw [neg, dite_eq_right hij, map_zero, h.eq_zero i j fun e => hij ?_]
      unfold deg
      dsimp only
      rw [e.1, sub_self]
  have hz : ∀ i j, col q i ≠ col q j → hG.lift (neg p q Ψ i j) = 0 := fun i j hij =>
    (hr i j).trans (h.eq_zero i j fun e => hij e.1)
  refine ⟨A, _, _, _, hG.lift, f, hz, h.ker, fun i => ?_⟩
  rw [map_hookField p q hG.lift hz, h.lowSpin]
  simp only [hr]

/-- **The Miura map.** For irrational `Ψ` there are a homomorphism `r` from the affine algebra of `𝔭` to a vertex
superalgebra `A`, and a homomorphism `f` from `W_{1+∞}(1, -Ψ)` to `A` whose kernel is the ideal of the box
`(L, M, M + n)`, such that `r(J) = f(J)`, `r(T) = f(T)`, `r(V) = f(V)`. -/
theorem exists_miura {k n : ℕ} (p : Fin k → Parity) (q : Fin n) {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)
    (hε : LinearIndependent ℚ ![(1 : K), -Ψ]) :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module K A) (_ : VertexSuperAlgebra K A)
      (r : VertexAlgHom K (NegAlgebra p q Ψ) A) (f : VertexAlgHom K (W1Inf K 1 (-Ψ) (hookLevel p n Ψ)) A),
      LinearMap.ker f.toLinearMap = boxIdeal hε _ (hookBox p n) ∧
        ∀ i, r (hookField p q Ψ i) = f (W1Inf.lowSpin 1 (-Ψ) _ i) := by
  -- the case `n = 1`
  obtain ⟨φ, hJ, hT, hV, hk, -⟩ := exists_one_hom hΨ hε p rfl
  have hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = ![oneJ p Ψ, oneT p Ψ, oneV p Ψ] i := fun i => by
    fin_cases i
    exacts [congrArg Subtype.val hJ, congrArg Subtype.val hT, congrArg Subtype.val hV]
  obtain ⟨A, _, _, _, r, f, -, h⟩ := exists_miura_of_hom p q hε rfl ((oneCoset p Ψ).valHom.comp φ) hφ
    ((ker_valHom_comp φ).trans hk)
  exact ⟨A, _, _, _, r, f, h⟩

end W1Infinity.BRST.Hook
