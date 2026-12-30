module

public import W1Infinity.BRST.SpectralFlow.Columns.FlowColumnSplit
public import VertexAlgebraTools.Modules.SpectralFlowTensorProducts

import W1Infinity.BRST.LineOperators.Columns.ColumnMaps

/-!
# The projection to two groups of columns and the modules with a flow

Let the columns be divided into two groups (`ColumnSplit`), and let `𝔭₁` and `𝔭₂` be the algebras of the matrix units of
degree `≤ 0` for the two groups. Let `g₁` and `g₂` be the restrictions of a flow `g` of all columns to the two groups
(`ColumnSplit.IsFlowSplit`). The affine algebra of `𝔭` acts on the affine algebra of `𝔭` with the letters of a
representation `ρ` by the modes with the flow `g` (`flowAct`). For the two groups there are the same modules with the
flows `g₁` and `g₂` and with letters of representations `ρ₁` and `ρ₂`. Let `f = splitNeg` be the projection that belongs
to a projection `ρ → ρ₁ ⊗ ρ₂`.

* `ColumnSplit.splitAlg`: **the projection of the affine algebra of `𝔭`** to the tensor product of the affine algebras
  of `𝔭₁` and `𝔭₂`, without letters. The projection `f` extends it (`ColumnSplit.splitNeg_negIncl`).
* `ColumnSplit.splitNeg_flowAct`: **`f` is linear for the modules with the flows**: `f(x₍ₘ₎v) = π(x)₍ₘ₎f(v)` for all
  elements `x` of the affine algebra of `𝔭`, where `π = splitAlg`. On the right side `π(x)` acts on the tensor product
  of the two modules with the flows `g₁` and `g₂` (`SpectralFlow.tensorModule`).
* `ColumnSplit.splitNeg_flowCosetAct`: **the action of `W_{1+∞}`.** Let `W_{1+∞}` act by homomorphisms to the cosets
  that map `J`, `T`, `V` to the fields `hookField`. Then `f(c₍ₘ₎v) = Δ(c)₍ₘ₎f(v)` for the coproduct `Δ`, where `Δ(c)`
  acts on the tensor product of the two modules with flows by `(a ⊗ b)₍ₘ₎(v ⊗ w) = ∑ᵢ a₍ᵢ₎v ⊗ b₍ₘ₋ᵢ₋₁₎w`.

*Proof.* For the second statement it is enough to consider the hatted currents `x = Ê_rs`
(`SpectralFlow.map_module_tensorModule`). If `r` and `s` belong to the same group, then `π(Ê_rs)` is the hatted current
of this group. Its charge is the same number `f_r - f_s`, and its constant is the same number `∑_t f_t (Ê_rr, Ê_tt)`,
because the form of the hatted currents vanishes for two rows in different columns, and for two rows in the same column
it depends only on this column. If `r` and `s` belong to different groups, then `π(Ê_rs) = 0`, and the constant of
`Ê_rs` is zero because `r ≠ s`. For the third statement one needs in addition that `π` maps the image of `c` in the
coset to the image of `Δ(c)`. This is known for the algebras with letters (`splitNeg_coset`), which contain the affine
algebras of `𝔭₁` and `𝔭₂`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.ColumnSplit

open VertexAlgebraTools VertexSuperAlgebra LinearOPE GeneratingFunctions W1Infinity.W1Inf W1Infinity.Fock
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ I₂ J J₁ J₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₁]
  [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] {n n₁ n₂ : ℕ} {p : I → Parity} {q : Fin n} {p₁ : I₁ → Parity}
  {q₁ : Fin n₁} {p₂ : I₂ → Parity} {q₂ : Fin n₂} (S : ColumnSplit p q p₁ q₁ p₂ q₂) (Ψ : K)

/-! ### The projection without letters -/

/-- The images of the hatted currents under the projection to the two groups, considered in the algebras with the ghosts
`c`. -/
private theorem map_family_neg (x : Neg I q) : superTensorHom (negToExt p₁ q₁ Ψ) (negToExt p₂ q₂ Ψ)
    (S.family (K := K) (Sum.elim (Voa.gen (negOPE p₁ q₁ Ψ)) fun _ => 0)
      (Sum.elim (Voa.gen (negOPE p₂ q₂ Ψ)) fun _ => 0) (.inl x)) =
    (S.hasOPE (gen_hasOPE (extOPE p₁ q₁ Ψ)) (gen_hasOPE (extOPE p₂ q₂ Ψ))).lift (negToExt p q Ψ (Voa.gen _ x)) := by
  rw [negToExt_gen, HasOPE.lift_gen]
  refine (S.map_family _ _ _).trans ?_
  by_cases hx : (.inl x : Neg I q ⊕ Pos I q) ∈ Set.range S.gen
  · obtain ⟨(a | a) | (b | b), hx⟩ := hx
    · rw [← hx, S.family_inl, S.family_inl]
      exact congrArg _ (negToExt_gen p₁ q₁ Ψ a)
    · exact absurd hx Sum.inr_ne_inl
    · rw [← hx, S.family_inr, S.family_inr]
      exact congrArg _ (negToExt_gen p₂ q₂ Ψ b)
    · exact absurd hx Sum.inr_ne_inl
  · rw [S.family_eq_zero hx, S.family_eq_zero hx]

/-- The images of the hatted currents under the projection to the two groups of columns have the operator products of
the hatted currents of `𝔭`. -/
theorem splitAlg_hasOPE : HasOPE (negOPE p q Ψ) fun x => S.family (K := K)
    (Sum.elim (Voa.gen (negOPE p₁ q₁ Ψ)) fun _ => 0) (Sum.elim (Voa.gen (negOPE p₂ q₂ Ψ)) fun _ => 0) (.inl x) := by
  -- the algebras with the ghosts `c` contain the affine algebras of `𝔭₁` and `𝔭₂`, and there the statement is known
  refine .of_injective (f := superTensorHom (negToExt p₁ q₁ Ψ) (negToExt p₂ q₂ Ψ))
    (TensorProduct.map_injective_of_flat_flat _ _ (negToExt_injective p₁ q₁ Ψ) (negToExt_injective p₂ q₂ Ψ)) ?_
  simp only [map_family_neg]
  exact (gen_hasOPE _).map ((S.hasOPE (gen_hasOPE (extOPE p₁ q₁ Ψ)) (gen_hasOPE (extOPE p₂ q₂ Ψ))).lift.comp
    (negToExt p q Ψ))

/-- **The projection of the affine algebra of `𝔭` to the two groups of columns**: the homomorphism to the tensor product
of the affine algebras of `𝔭₁` and `𝔭₂` that maps the hatted currents with two rows in the same group to the hatted
currents of this group, and the other hatted currents to zero. -/
def splitAlg : VertexAlgHom K (NegAlgebra p q Ψ) (NegAlgebra p₁ q₁ Ψ ⊗[K] NegAlgebra p₂ q₂ Ψ) :=
  (S.splitAlg_hasOPE Ψ).lift

/-- The value of the projection on a hatted current. -/
private theorem splitAlg_gen (x : Neg I q) : S.splitAlg Ψ (Voa.gen _ x) = S.family (K := K)
    (Sum.elim (Voa.gen (negOPE p₁ q₁ Ψ)) fun _ => 0) (Sum.elim (Voa.gen (negOPE p₂ q₂ Ψ)) fun _ => 0) (.inl x) :=
  (S.splitAlg_hasOPE Ψ).lift_gen x

omit [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] in
/-- A hatted current belongs to the first group, or to the second group, or its rows belong to different groups. -/
private theorem neg_cases (x : Neg I q) :
    (∃ a : Neg I₁ q₁, S.gen (.inl (.inl a)) = .inl x) ∨ (∃ b : Neg I₂ q₂, S.gen (.inr (.inl b)) = .inl x) ∨
      (.inl x : Neg I q ⊕ Pos I q) ∉ Set.range S.gen := by
  by_cases hx : (.inl x : Neg I q ⊕ Pos I q) ∈ Set.range S.gen
  · obtain ⟨(a | a) | (b | b), hx⟩ := hx
    · exact .inl ⟨a, hx⟩
    · exact absurd hx Sum.inr_ne_inl
    · exact .inr (.inl ⟨b, hx⟩)
    · exact absurd hx Sum.inr_ne_inl
  · exact .inr (.inr hx)

variable {S} {ρ : GlRep K (rowParity (n := n) p) J} {ρ₁ : GlRep K (rowParity (n := n₁) p₁) J₁}
  {ρ₂ : GlRep K (rowParity (n := n₂) p₂) J₂} {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)} (h : S.IsLetterSplit ρ ρ₁ ρ₂ pr)

/-- **The projections with and without letters are compatible**: on the affine algebra of `𝔭` the projection of the
algebra with letters is the projection `splitAlg`. -/
theorem splitNeg_negIncl (x : NegAlgebra p q Ψ) : splitNeg Ψ h (negIncl q Ψ ρ x) =
    superTensorHom (negIncl q₁ Ψ ρ₁) (negIncl q₂ Ψ ρ₂) (S.splitAlg Ψ x) := by
  refine DFunLike.congr_fun (f := (splitNeg Ψ h).comp (negIncl q Ψ ρ))
    (g := (superTensorHom (negIncl q₁ Ψ ρ₁) (negIncl q₂ Ψ ρ₂)).comp (S.splitAlg Ψ)) (Voa.hom_ext fun x => ?_) x
  change splitNeg Ψ h (negIncl q Ψ ρ (Voa.gen _ x)) = superTensorHom _ _ (S.splitAlg Ψ (Voa.gen _ x))
  rw [splitAlg_gen, S.map_family, extendHom_gen]
  refine ((splitNeg_hasOPE Ψ h).lift_gen (.inl x)).trans (congrArg₂ (fun φ₁ φ₂ => S.family (K := K) φ₁ φ₂ (.inl x))
    (funext fun a => ?_) (funext fun b => ?_))
  · rcases a with a | a
    · exact (extendHom_gen _ a).symm
    · exact (map_zero _).symm
  · rcases b with b | b
    · exact (extendHom_gen _ b).symm
    · exact (map_zero _).symm

/-! ### The modules with a flow -/

variable {g : Fin n → ℕ} {g₁ : Fin n₁ → ℕ} {g₂ : Fin n₂ → ℕ} (hg : S.IsFlowSplit g g₁ g₂)
include hg

omit [Algebra ℚ K] in
/-- The constant `∑_t f_t (Ê_rs, Ê_tt)`, for `r = s`, of a hatted current `Ê_rs` of the first group is the same number
for the flow `g` of all columns and for the flow `g₁` of the first group. -/
private theorem const_inl (a : Neg I₁ q₁) : (if S.rows (.inl a.1.1) = S.rows (.inl a.1.2) then
    ∑ t, (rowFlow I g t : K) * columnForm p q Ψ (S.rows (.inl a.1.1), S.rows (.inl a.1.2)) (t, t) else 0) =
      if a.1.1 = a.1.2 then ∑ t, (rowFlow I₁ g₁ t : K) * columnForm p₁ q₁ Ψ a.1 (t, t) else 0 := by
  have h1 : ∀ t, columnForm p q Ψ (S.rows (.inl a.1.1), S.rows (.inl a.1.2)) (S.rows (.inl t), S.rows (.inl t)) =
      columnForm p₁ q₁ Ψ a.1 (t, t) := fun t =>
    ((S.gen_isSublist Ψ).double (.inl (.inl a)) (.inl (.inl ⟨(t, t), (sub_self _).le⟩))).symm
  -- the form vanishes for two rows in different groups
  have h2 : ∀ t, columnForm p q Ψ (S.rows (.inl a.1.1), S.rows (.inl a.1.2)) (S.rows (.inr t), S.rows (.inr t)) =
      0 := fun t => ((S.gen_isSublist Ψ).double (.inl (.inl a)) (.inr (.inl ⟨(t, t), (sub_self _).le⟩))).symm
  rw [← S.rows.sum_comp, Fintype.sum_sum_type]
  simp only [h1, h2, hg.inl, mul_zero, Finset.sum_const_zero, add_zero, S.rows.apply_eq_iff_eq, Sum.inl.injEq]

omit [Algebra ℚ K] in
/-- The constant `∑_t f_t (Ê_rs, Ê_tt)`, for `r = s`, of a hatted current `Ê_rs` of the second group is the same number
for the flow `g` of all columns and for the flow `g₂` of the second group. -/
private theorem const_inr (b : Neg I₂ q₂) : (if S.rows (.inr b.1.1) = S.rows (.inr b.1.2) then
    ∑ t, (rowFlow I g t : K) * columnForm p q Ψ (S.rows (.inr b.1.1), S.rows (.inr b.1.2)) (t, t) else 0) =
      if b.1.1 = b.1.2 then ∑ t, (rowFlow I₂ g₂ t : K) * columnForm p₂ q₂ Ψ b.1 (t, t) else 0 := by
  have h1 : ∀ t, columnForm p q Ψ (S.rows (.inr b.1.1), S.rows (.inr b.1.2)) (S.rows (.inr t), S.rows (.inr t)) =
      columnForm p₂ q₂ Ψ b.1 (t, t) := fun t =>
    ((S.gen_isSublist Ψ).double (.inr (.inl b)) (.inr (.inl ⟨(t, t), (sub_self _).le⟩))).symm
  -- the form vanishes for two rows in different groups
  have h2 : ∀ t, columnForm p q Ψ (S.rows (.inr b.1.1), S.rows (.inr b.1.2)) (S.rows (.inl t), S.rows (.inl t)) =
      0 := fun t => ((S.gen_isSublist Ψ).double (.inr (.inl b)) (.inl (.inl ⟨(t, t), (sub_self _).le⟩))).symm
  rw [← S.rows.sum_comp, Fintype.sum_sum_type]
  simp only [h1, h2, hg.inr, mul_zero, Finset.sum_const_zero, zero_add, S.rows.apply_eq_iff_eq, Sum.inr.injEq]

/-- **The projection to two groups of columns is linear for the modules with flows.** Let `g₁` and `g₂` be the
restrictions of the flow `g` to the two groups. For an element `x` of the affine algebra of `𝔭` the projection of
`x₍ₘ₎v`, where `x` acts with the flow `g`, is `π(x)₍ₘ₎` applied to the projection of `v`. Here `π = splitAlg` is the
projection without letters, and `π(x)` acts on the tensor product of the two modules with the flows `g₁` and `g₂`. -/
theorem splitNeg_flowAct (m : ℤ) (x : NegAlgebra p q Ψ) (v : NegExt q Ψ ρ) :
    splitNeg Ψ h ((flowAct q g Ψ ρ).act m x v) = ((negFlow p₁ q₁ g₁ Ψ).tensorModule (negFlow p₂ q₂ g₂ Ψ)
      (negIncl q₁ Ψ ρ₁) (negIncl q₂ Ψ ρ₂)).act m (S.splitAlg Ψ x) (splitNeg Ψ h v) := by
  refine LinearOPE.SpectralFlow.map_module_tensorModule (negFlow p₁ q₁ g₁ Ψ) (negFlow p₂ q₂ g₂ Ψ) (negIncl q₁ Ψ ρ₁)
    (negIncl q₂ Ψ ρ₂)
    (negFlow p q g Ψ) (negIncl q Ψ ρ) (S.splitAlg Ψ) (splitNeg Ψ h) (fun _ => splitNeg_negIncl Ψ h _) (fun x => ?_)
    m x v
  obtain ⟨a, hx⟩ | ⟨b, hx⟩ | hx := S.neg_cases x
  · obtain rfl := Sum.inl_injective hx
    refine .inl ⟨a, ?_, congrArg₂ (· - ·) (hg.inl _) (hg.inl _), const_inl Ψ hg a⟩
    rw [splitAlg_gen, ← hx, S.family_inl]
    rfl
  · obtain rfl := Sum.inl_injective hx
    refine .inr (.inl ⟨b, ?_, congrArg₂ (· - ·) (hg.inr _) (hg.inr _), const_inr Ψ hg b⟩)
    rw [splitAlg_gen, ← hx, S.family_inr]
    rfl
  · -- a diagonal current belongs to one of the groups
    refine .inr (.inr ⟨?_, ite_eq_right fun h1 => hx ?_⟩)
    · rw [splitAlg_gen, S.family_eq_zero hx]
    · exact S.mem_range_gen_iff.mpr (by rw [h1])

/-! ### The action of `W_{1+∞}` -/

variable {Ψ} {ψ₁ ψ₂ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (hψ₁ : ψ₁ = hookLevel p₁ n₁ Ψ) (hψ₂ : ψ₂ = hookLevel p₂ n₂ Ψ)
  {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (hookCoset p q Ψ).carrier}
  {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p₁ q₁ Ψ).carrier}
  {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (hookCoset p₂ q₂ Ψ).carrier}
  (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q Ψ i)
  (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₁ q₁ Ψ i)
  (hφ₂ : ∀ i, (φ₂ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₂ q₂ Ψ i)
include h h0 h1 hψ₁ hψ₂ hφ hφ₁ hφ₂

omit hg in
/-- The projection `splitAlg` maps the image of an element of `W_{1+∞}` in the coset to the image of its coproduct. -/
private theorem splitAlg_coset (c : W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) : S.splitAlg Ψ (φ c).1 =
    superTensorHom ((hookCoset p₁ q₁ Ψ).valHom.comp φ₁) ((hookCoset p₂ q₂ Ψ).valHom.comp φ₂)
      (coprod 1 (-Ψ) ψ₁ ψ₂ c) := by
  -- it is enough to compare the images in the algebras with letters
  have hi : Function.Injective (superTensorHom (negIncl q₁ Ψ ρ₁) (negIncl q₂ Ψ ρ₂)) :=
    TensorProduct.map_injective_of_flat_flat _ _ (extendHom_injective _) (extendHom_injective _)
  apply hi
  rw [← splitNeg_negIncl Ψ h, splitNeg_coset h0 h1 h hψ₁ hψ₂ hφ hφ₁ hφ₂]
  generalize coprod 1 (-Ψ) ψ₁ ψ₂ c = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => rfl

/-- **The projection to two groups of columns and the action of `W_{1+∞}` with a flow.** Let `Ψ ≠ 0, 1`, let `g₁` and
`g₂` be the restrictions of the flow `g` to the two groups, and let `W_{1+∞}` act on the three algebras with letters by
homomorphisms `φ`, `φ₁`, `φ₂` to the cosets that map `J`, `T`, `V` to the fields `hookField`, for the modules with the
flows `g`, `g₁`, `g₂`. The levels for `φ₁` and `φ₂` are those of the two groups. The projection of `c₍ₘ₎v` is `Δ(c)₍ₘ₎`
applied to the projection of `v`, where `Δ` is the coproduct, and `Δ(c)` acts on the tensor product of the two modules
over `W_{1+∞}`. -/
theorem splitNeg_flowCosetAct (m : ℤ) (c : W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (v : NegExt q Ψ ρ) :
    letI := flowCosetAct q₁ g₁ ρ₁ φ₁
    letI := flowCosetAct q₂ g₂ ρ₂ φ₂
    splitNeg Ψ h ((flowAct q g Ψ ρ).act m (φ c).1 v) = (VertexModule.tensor : VertexModule K
      (W1Inf K 1 (-Ψ) ψ₁ ⊗[K] W1Inf K 1 (-Ψ) ψ₂) (NegExt q₁ Ψ ρ₁ ⊗[K] NegExt q₂ Ψ ρ₂)).act m
        (coprod 1 (-Ψ) ψ₁ ψ₂ c) (splitNeg Ψ h v) := by
  rw [splitNeg_flowAct Ψ h hg, splitAlg_coset h h0 h1 hψ₁ hψ₂ hφ hφ₁ hφ₂]
  exact LinearOPE.SpectralFlow.tensorModule_superTensorHom (negFlow p₁ q₁ g₁ Ψ) (negFlow p₂ q₂ g₂ Ψ) (negIncl q₁ Ψ ρ₁)
    (negIncl q₂ Ψ ρ₂)
    _ _ m _ _

end W1Infinity.BRST.Hook.ColumnSplit
