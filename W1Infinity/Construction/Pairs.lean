module

public import W1Infinity.Construction.RankTwo
public import W1Infinity.Construction.PairIndex
public import VertexAlgebraTools.Constructions.SubalgebraOperations
public import VertexAlgebraTools.FreeBosons.TensorProducts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The adjacent-pair subalgebras and their PBW inclusions

Let `F_L` be the vertex algebra of `L` free bosons of level `α + 1`, where `α` is an element of a commutative
`ℚ`-algebra, and let `W_L` be the span of the Miura monomials, the ordered products of derivatives of the Miura fields
`U₁, …, U_L` of these bosons (`PBWSpan α L`, `W1Infinity.Construction.RankTwo`). For two neighbours `k`, `k + 1` this
file defines the vertex subalgebra

`A_k = W_2 ⊗ F_{L-2} ⊆ F_L`,

where `W_2` is formed with the bosons `k` and `k + 1`, and `F_{L-2}` is the algebra of the other bosons
(`adjPairSubalg α L k hk`, with the inequality `hk : k + 1 < L`). So `A_k` is defined by a condition on one pair of
neighbours.

* `miuraU_mem_adjPairSubalg`: every Miura field `U_s` of `L` bosons lies in `A_k`, for all `k` with `k + 1 < L`.
* `PBWSpan_le_adjPairSubalg`: `W_L` is contained in `A_k`, for all these `k`.
* `mul_mem_adjPairSubalg`: if `u` lies in `W_2` and `v` is a state of the bosons different from `k` and `k + 1`, the
  product of the polynomials `u` and `v` lies in `A_k`.

For the first statement divide the bosons into those before the pair, the pair, and those after it. The coproduct
formula of the Miura fields (`miuraU_coproduct_eq`, `W1Infinity.Construction.Miura`), applied twice, writes `U_s` as a
combination of products of derivatives of the Miura fields of the three groups. The second statement follows, because
`A_k` is closed under products and derivatives.

The statements hold for every `α`. If `L ≥ 2`, the space `W_L` is equal to the intersection of all the `A_k`. This is
not proved here but in `W1Infinity.Construction.FixedRank`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open VertexAlgebraTools

open scoped TensorProduct

section AdjPairSubalg

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

/-- The vertex subalgebra `A_k = W_2 ⊗ F_{L-2}` of the algebra of `L` free bosons of level `α + 1`, for two neighbours
`k` and `k + 1`. Here `W_2` is the span of the Miura monomials of the two bosons `k` and `k + 1` (`w2Subalgebra α`),
and `F_{L-2}` is the algebra of the other `L - 2` bosons. The argument `hk` is the inequality `k + 1 < L`, and `α`
is an element of a commutative `ℚ`-algebra. -/
def adjPairSubalg (α : 𝕜) (L k : ℕ) (hk : k + 1 < L) :
    VertexSubalgebra 𝕜 (FreeBosons 𝕜 L (α + 1)) :=
  letI : VertexSuperAlgebra 𝕜
      (FreeBosons 𝕜 2 (α + 1) ⊗[𝕜] FreeBosons 𝕜 (L - 2) (α + 1)) :=
    instVertexSuperAlgebraTensor
  let f : VertexAlgHom 𝕜
      (FreeBosons 𝕜 2 (α + 1) ⊗[𝕜] FreeBosons 𝕜 (L - 2) (α + 1))
      (FreeBosons 𝕜 L (α + 1)) :=
    (FreeBosons.renameBosonsHom (adjPairEquiv L k hk) (adjPairEquiv L k hk).injective).comp
      (bosonJoin 2 (L - 2) (α + 1))
  VertexSubalgebra.map f
    (VertexSubalgebra.tensorEven (w2Subalgebra α)
      (VertexSubalgebra.top (FreeBosons 𝕜 (L - 2) (α + 1))))

/-- A criterion for the elements of `A_k` (`adjPairSubalg α L k hk`). Let `u` be an element of `W_2`, the span of the
Miura monomials of two bosons (`PBWSpan α 2`), and let `v` be a state of `M` bosons. Read the two bosons of `u` as
the bosons `k` and `k + 1`, and the bosons of `v` as some of the others, by a map `g` of the indices that does not
take the values `k` and `k + 1`. Then the product of the polynomials `u` and `v` lies in `A_k`. -/
theorem mul_mem_adjPairSubalg (α : 𝕜) {L k : ℕ} (hk : k + 1 < L)
    {u : FreeBosons 𝕜 2 (α + 1)} (hu : u ∈ PBWSpan α 2)
    {M : ℕ} (g : Fin M → Fin L) (hg : ∀ j : Fin M, g j ≠ ⟨k, by omega⟩ ∧ g j ≠ ⟨k + 1, hk⟩)
    (v : FreeBosons 𝕜 M (α + 1)) :
    (⟨MvPolynomial.rename (fun p : Fin 2 × ℕ => (if p.1 = 0 then ⟨k, by omega⟩ else ⟨k + 1, hk⟩, p.2)) u.val *
      (FreeBosons.renameBosons g v).val⟩ : FreeBosons 𝕜 L (α + 1)) ∈
      (adjPairSubalg α L k hk).carrier := by
  let : VertexSuperAlgebra 𝕜
      (FreeBosons 𝕜 2 (α + 1) ⊗[𝕜] FreeBosons 𝕜 (L - 2) (α + 1)) :=
    instVertexSuperAlgebraTensor
  have hge2 : ∀ j : Fin M, 2 ≤ ((adjPairEquiv L k hk).symm (g j)).1 := by
    intro j
    have hne0 := (hg j).1
    have hne1 := (hg j).2
    dsimp only [adjPairEquiv, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk]
    split_ifs with h1 h2 h3
    · dsimp only; omega
    · exfalso; exact hne0 (Fin.ext h2)
    · exfalso; exact hne1 (Fin.ext h3)
    · dsimp only; omega
  let g' : Fin M → Fin (L - 2) := fun j =>
    ⟨((adjPairEquiv L k hk).symm (g j)).1 - 2, by
      have h1 := hge2 j
      have hlt := ((adjPairEquiv L k hk).symm (g j)).isLt
      omega⟩
  have hg'_eq : ∀ j : Fin M, adjPairEquiv L k hk (Fin.natAdd 2 (g' j)) = g j := by
    intro j
    have h1 := hge2 j
    have hnat : Fin.natAdd 2 (g' j) = (adjPairEquiv L k hk).symm (g j) := by
      apply Fin.ext; simp only [Fin.val_natAdd, g']; omega
    rw [hnat, Equiv.apply_symm_apply]
  let v' : FreeBosons 𝕜 (L - 2) (α + 1) := FreeBosons.renameBosons g' v
  refine Submodule.mem_map.mpr ⟨u ⊗ₜ[𝕜] v', Submodule.subset_span ⟨u, hu, v', trivial, rfl⟩, ?_⟩
  apply FreeBosons.ext
  change (FreeBosons.renameBosons (adjPairEquiv L k hk)
    (FreeBosons.joinLinear 2 (L - 2) (u ⊗ₜ[𝕜] v'))).val = _
  rw [FreeBosons.renameBosons_val, FreeBosons.joinLinear_tmul, map_mul,
    FreeBosons.renameBosons_val, FreeBosons.renameBosons_val,
    FreeBosons.renameBosons_val, FreeBosons.renameBosons_val,
    MvPolynomial.rename_rename, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  refine congrArg₂ (· * ·) ?_ ?_
  · apply congrArg (fun fn => MvPolynomial.rename fn u.val)
    funext ⟨i, r⟩
    fin_cases i
    · exact Prod.ext (Fin.ext (by
        simp only [Function.comp_apply, adjPairEquiv, Equiv.coe_fn_mk, Fin.val_castAdd,
          ↓reduceDIte]
        split_ifs with h
        · rfl
        · exact absurd rfl h)) rfl
    · exact Prod.ext (Fin.ext (by
        simp only [Function.comp_apply, adjPairEquiv, Equiv.coe_fn_mk, Fin.val_castAdd,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte]
        rw [ite_eq_right (by decide : (⟨1, by decide⟩ : Fin 2) ≠ 0)])) rfl
  · apply congrArg (fun fn => MvPolynomial.rename fn v.val)
    funext ⟨j, r⟩
    exact Prod.ext (hg'_eq j) rfl

omit [Algebra ℚ 𝕜] in
/-- The Leibniz rule for the powers of the derivation `T` of polynomials over a commutative ring:
`Tʳ(p q) = ∑ⱼ C(r,j) (Tʲp)(T^{r-j}q)`, where the sum is over `0 ≤ j ≤ r`. -/
private theorem iter_T_poly_mul {L : ℕ} (r : ℕ) (p q : MvPolynomial (Fin L × ℕ) 𝕜) :
    ((FreeBosons.T_poly (𝕜 := 𝕜) L)^[r]) (p * q) =
      ∑ j ∈ Finset.range (r + 1),
        ((Nat.choose r j : ℕ) : 𝕜) •
          ((((FreeBosons.T_poly (𝕜 := 𝕜) L)^[j]) p) *
            (((FreeBosons.T_poly (𝕜 := 𝕜) L)^[r - j]) q)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp_rw [map_smul, FreeBosons.T_poly_mul, smul_add, Finset.sum_add_distrib]
    let term (k : ℕ) : MvPolynomial (Fin L × ℕ) 𝕜 :=
      (((FreeBosons.T_poly (𝕜 := 𝕜) L)^[k]) p) *
        (((FreeBosons.T_poly (𝕜 := 𝕜) L)^[r + 1 - k]) q)
    have hL1 : ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : 𝕜) •
          (FreeBosons.T_poly L (((FreeBosons.T_poly L)^[j]) p) *
            ((FreeBosons.T_poly L)^[r - j]) q) =
        ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : 𝕜) • term (j + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [term, Function.iterate_succ_apply', Nat.add_sub_add_right]
    have hL2 : ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : 𝕜) •
          (((FreeBosons.T_poly L)^[j]) p *
            FreeBosons.T_poly L (((FreeBosons.T_poly L)^[r - j]) q)) =
        ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : 𝕜) • term j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : r + 1 - j = (r - j) + 1 := by omega
      simp only [term, hsub, Function.iterate_succ_apply']
    rw [hL1, hL2]
    change (∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : 𝕜) • term (j + 1)) +
        (∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : 𝕜) • term j) =
      ∑ j ∈ Finset.range (r + 1 + 1), ((Nat.choose (r + 1) j : ℕ) : 𝕜) • term j
    rw [Finset.sum_range_succ (f := fun j => ((Nat.choose r j : ℕ) : 𝕜) • term (j + 1)),
      Finset.sum_range_succ' (f := fun j => ((Nat.choose r j : ℕ) : 𝕜) • term j),
      Finset.sum_range_succ' (f := fun j => ((Nat.choose (r + 1) j : ℕ) : 𝕜) • term j),
      Finset.sum_range_succ (f := fun j => ((Nat.choose (r + 1) (j + 1) : ℕ) : 𝕜) • term (j + 1))]
    have hmid : ∑ j ∈ Finset.range r, ((Nat.choose (r + 1) (j + 1) : ℕ) : 𝕜) • term (j + 1) =
        (∑ j ∈ Finset.range r, ((Nat.choose r j : ℕ) : 𝕜) • term (j + 1)) +
        (∑ j ∈ Finset.range r, ((Nat.choose r (j + 1) : ℕ) : 𝕜) • term (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_smul, Nat.choose_succ_succ, Nat.cast_add]
    rw [hmid]
    simp only [Nat.choose_self, Nat.choose_zero_right]
    abel

omit [Algebra ℚ 𝕜] in
private theorem val_sum {M : ℕ} {κ : 𝕜} {ι : Type*} (t : Finset ι)
    (f : ι → FreeBosons 𝕜 M κ) :
    (∑ x ∈ t, f x).val = ∑ x ∈ t, (f x).val :=
  map_sum (FreeBosons.toPolyEquiv (L := M) (κ := κ)) f t

/-- Every Miura field `U_s` of `L` bosons lies in the vertex subalgebra `A_k` (`adjPairSubalg α L k hk`), for all `s`
and every `k` with `k + 1 < L`. The proof applies the coproduct formula `miuraU_coproduct_eq` twice, to separate the
bosons before the pair, the pair, and the bosons after it. -/
theorem miuraU_mem_adjPairSubalg (α : 𝕜) {L k : ℕ} (hk : k + 1 < L) (s : ℕ) :
    FreeBosons.miuraU α L s ∈ (adjPairSubalg α L k hk).carrier := by
  have hL : L = k + (2 + (L - k - 2)) := by omega
  have hcast : ∀ (n m : ℕ) (h : n = m) (t : ℕ),
      (FreeBosons.miuraU α n t).val =
        MvPolynomial.rename (fun p : Fin m × ℕ => (Fin.cast h.symm p.1, p.2))
          (FreeBosons.miuraU α m t).val := by
    intro n m h t; subst h
    have hid : (fun p : Fin n × ℕ => (Fin.cast rfl p.1, p.2)) = id := by funext ⟨i, r⟩; rfl
    rw [hid, MvPolynomial.rename_id, AlgHom.id_apply]
  have hcop1 := FreeBosons.miuraU_coproduct_eq α k (2 + (L - k - 2)) s
  have hval : (FreeBosons.miuraU α L s).val =
      ∑ a ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - a + 1),
        ((-1 : 𝕜) ^ r * genChoose ((k : 𝕜) - (a : 𝕜)) r * α ^ r) •
          (MvPolynomial.rename (fun p : Fin k × ℕ =>
              (Fin.cast hL.symm (Fin.castAdd (2 + (L - k - 2)) p.1), p.2))
              (FreeBosons.miuraU α k a).val *
            MvPolynomial.rename (fun p : Fin (2 + (L - k - 2)) × ℕ =>
              (Fin.cast hL.symm (Fin.natAdd k p.1), p.2))
              (((FreeBosons.T (L := 2 + (L - k - 2)) (κ := α + 1))^[r])
                (FreeBosons.miuraU α (2 + (L - k - 2)) (s - a - r))).val) := by
    rw [hcast L (k + (2 + (L - k - 2))) hL s, hcop1]
    simp_rw [val_sum, map_sum, FreeBosons.smul_val, map_smul,
      FreeBosons.joinLinear_tmul, map_mul,
      FreeBosons.renameBosons_val, MvPolynomial.rename_rename]
    rfl
  have hsum_eq : FreeBosons.miuraU α L s =
      ∑ a ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - a + 1),
        ((-1 : 𝕜) ^ r * genChoose ((k : 𝕜) - (a : 𝕜)) r * α ^ r) •
          (⟨MvPolynomial.rename (fun p : Fin k × ℕ =>
              (Fin.cast hL.symm (Fin.castAdd (2 + (L - k - 2)) p.1), p.2))
              (FreeBosons.miuraU α k a).val *
            MvPolynomial.rename (fun p : Fin (2 + (L - k - 2)) × ℕ =>
              (Fin.cast hL.symm (Fin.natAdd k p.1), p.2))
              (((FreeBosons.T (L := 2 + (L - k - 2)) (κ := α + 1))^[r])
                (FreeBosons.miuraU α (2 + (L - k - 2)) (s - a - r))).val⟩ :
            FreeBosons 𝕜 L (α + 1)) := by
    apply FreeBosons.ext
    rw [hval]
    simp_rw [val_sum, FreeBosons.smul_val]
  rw [hsum_eq]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
  let b := s - a - r
  have hcop2 := FreeBosons.miuraU_coproduct_eq α 2 (L - k - 2) b
  have hiterT_val : ∀ {M : ℕ} (t : ℕ) (v : FreeBosons 𝕜 M (α + 1)),
      (((FreeBosons.T (L := M) (κ := α + 1))^[t]) v).val =
        ((FreeBosons.T_poly (𝕜 := 𝕜) M)^[t]) v.val := by
    intro M t v
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', FreeBosons.T_val, ih]
  have hiterT_ren : ∀ {M₁ M₂ : ℕ} (f : Fin M₁ → Fin M₂) (t : ℕ) (p : MvPolynomial (Fin M₁ × ℕ) 𝕜),
      ((FreeBosons.T_poly (𝕜 := 𝕜) M₂)^[t])
        (MvPolynomial.rename (fun q : Fin M₁ × ℕ => (f q.1, q.2)) p) =
      MvPolynomial.rename (fun q : Fin M₁ × ℕ => (f q.1, q.2))
        (((FreeBosons.T_poly (𝕜 := 𝕜) M₁)^[t]) p) := by
    intro M₁ M₂ f t p
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have h := congrArg FreeBosons.val
        (FreeBosons.renameBosons_T (κ := α + 1) f
          (⟨((FreeBosons.T_poly (𝕜 := 𝕜) M₁)^[t]) p⟩ : FreeBosons 𝕜 M₁ (α + 1)))
      simpa [FreeBosons.T_val, FreeBosons.renameBosons_val] using h.symm
  have hU2_mem : ∀ c : ℕ, FreeBosons.miuraU α 2 c ∈ PBWSpan α 2 := by
    intro c
    rcases c with _ | _ | _ | c'
    · exact vac_mem_PBWSpan α 2
    · have h1 : inFilt 2 (Finsupp.single (0, 0) 1) := by
        intro p hp
        have hpe : p = (0, 0) := by
          by_contra hne; exact Finsupp.mem_support_iff.mp hp (Finsupp.single_eq_of_ne hne)
        rw [hpe]; omega
      have hev : evalMiuraPBW α 2 (Finsupp.single (0, 0) 1) = FreeBosons.miuraU α 2 1 := by
        simp [evalMiuraPBW, wMonList_single_one, ← FreeBosons.vac_eq,
          VertexSuperAlgebra.prod_vac_neg_one]
      exact hev ▸ evalMiuraPBW_mem_PBWSpan α 2 h1
    · have h2 : inFilt 2 (Finsupp.single (1, 0) 1) := by
        intro p hp
        have hpe : p = (1, 0) := by
          by_contra hne; exact Finsupp.mem_support_iff.mp hp (Finsupp.single_eq_of_ne hne)
        rw [hpe]; omega
      have hev : evalMiuraPBW α 2 (Finsupp.single (1, 0) 1) = FreeBosons.miuraU α 2 2 := by
        simp [evalMiuraPBW, wMonList_single_one, ← FreeBosons.vac_eq,
          VertexSuperAlgebra.prod_vac_neg_one]
      exact hev ▸ evalMiuraPBW_mem_PBWSpan α 2 h2
    · rw [FreeBosons.miuraU_eq_zero_of_lt α 2 (c' + 3) (by omega)]
      exact Submodule.zero_mem _
  let embRest : Fin (k + (L - k - 2)) → Fin L := fun j =>
    if h : j.1 < k then Fin.cast hL.symm (Fin.castAdd (2 + (L - k - 2)) ⟨j.1, h⟩)
    else Fin.cast hL.symm (Fin.natAdd k (Fin.natAdd 2 ⟨j.1 - k, by omega⟩))
  have hembRest_disj : ∀ j : Fin (k + (L - k - 2)),
      embRest j ≠ ⟨k, by omega⟩ ∧ embRest j ≠ ⟨k + 1, hk⟩ := by
    intro j
    simp only [embRest]
    split_ifs with h
    · exact ⟨fun heq => by have := congrArg Fin.val heq; simp only [Fin.val_cast, Fin.val_castAdd] at this; omega,
        fun heq => by have := congrArg Fin.val heq; simp only [Fin.val_cast, Fin.val_castAdd] at this; omega⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; simp only [Fin.val_cast, Fin.val_natAdd] at this; omega,
        fun heq => by have := congrArg Fin.val heq; simp only [Fin.val_cast, Fin.val_natAdd] at this; omega⟩
  have hT_U2_mem : ∀ c j : ℕ,
      ((FreeBosons.T (L := 2) (κ := α + 1))^[j]) (FreeBosons.miuraU α 2 c) ∈
        PBWSpan α 2 := by
    intro c j
    induction j with
    | zero => exact hU2_mem c
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (w2Subalgebra α).T_mem' ih
  have hexpand :
      (⟨MvPolynomial.rename (fun p : Fin k × ℕ =>
          (Fin.cast hL.symm (Fin.castAdd (2 + (L - k - 2)) p.1), p.2))
          (FreeBosons.miuraU α k a).val *
        MvPolynomial.rename (fun p : Fin (2 + (L - k - 2)) × ℕ =>
          (Fin.cast hL.symm (Fin.natAdd k p.1), p.2))
          (((FreeBosons.T (L := 2 + (L - k - 2)) (κ := α + 1))^[r])
            (FreeBosons.miuraU α (2 + (L - k - 2)) b)).val⟩ :
          FreeBosons 𝕜 L (α + 1)) =
      ∑ c ∈ Finset.range (b + 1), ∑ t ∈ Finset.range (b - c + 1), ∑ j ∈ Finset.range (r + 1),
        (((-1 : 𝕜) ^ t * genChoose ((2 : 𝕜) - (c : 𝕜)) t * α ^ t) * ((Nat.choose r j : ℕ) : 𝕜)) •
          (⟨MvPolynomial.rename (fun p : Fin 2 × ℕ => (if p.1 = 0 then ⟨k, by omega⟩ else ⟨k + 1, hk⟩, p.2))
              (((FreeBosons.T (L := 2) (κ := α + 1))^[j]) (FreeBosons.miuraU α 2 c)).val *
            (FreeBosons.renameBosons embRest
              (FreeBosons.joinLinear (κ := α + 1) k (L - k - 2)
                (FreeBosons.miuraU α k a ⊗ₜ[𝕜]
                  ((FreeBosons.T (L := L - k - 2) (κ := α + 1))^[r - j])
                    (((FreeBosons.T (L := L - k - 2) (κ := α + 1))^[t])
                      (FreeBosons.miuraU α (L - k - 2) (b - c - t)))))).val⟩ :
            FreeBosons 𝕜 L (α + 1)) := by
    apply FreeBosons.ext
    rw [hiterT_val, hcop2]
    have hiter_sum : ∀ (m : ℕ) (u : Finset ℕ)
        (f : ℕ → MvPolynomial (Fin (2 + (L - k - 2)) × ℕ) 𝕜),
        ((FreeBosons.T_poly (𝕜 := 𝕜) (2 + (L - k - 2)))^[m]) (∑ x ∈ u, f x) =
          ∑ x ∈ u, ((FreeBosons.T_poly (𝕜 := 𝕜) (2 + (L - k - 2)))^[m]) (f x) := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro u f
        simp_rw [Function.iterate_succ_apply']
        rw [ih u f, map_sum]
    have hiter_smul : ∀ (m : ℕ) (c : 𝕜) (p : MvPolynomial (Fin (2 + (L - k - 2)) × ℕ) 𝕜),
        ((FreeBosons.T_poly (𝕜 := 𝕜) (2 + (L - k - 2)))^[m]) (c • p) =
          c • ((FreeBosons.T_poly (𝕜 := 𝕜) (2 + (L - k - 2)))^[m]) p := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro c p
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih c p, map_smul]
    simp_rw [val_sum, FreeBosons.smul_val, FreeBosons.joinLinear_tmul,
      hiter_sum, hiter_smul, iter_T_poly_mul, Finset.smul_sum, map_sum, map_smul, Finset.mul_sum,
      mul_smul_comm, smul_smul]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [FreeBosons.renameBosons_val, FreeBosons.renameBosons_val,
      FreeBosons.renameBosons_val, FreeBosons.joinLinear_tmul,
      FreeBosons.renameBosons_val, FreeBosons.renameBosons_val,
      map_mul, map_mul, hiterT_ren, hiterT_ren, hiterT_val, hiterT_val, hiterT_val, hiterT_val,
      MvPolynomial.rename_rename, MvPolynomial.rename_rename,
      MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    have hf1 : (fun p : Fin 2 × ℕ => (Fin.cast hL.symm (Fin.natAdd k (Fin.castAdd (L - k - 2) p.1)), p.2)) =
        (fun p : Fin 2 × ℕ => (if p.1 = 0 then (⟨k, by omega⟩ : Fin L) else ⟨k + 1, hk⟩, p.2)) := by
      funext ⟨i, m⟩; fin_cases i
      · exact Prod.ext (Fin.ext (by simp)) rfl
      · exact Prod.ext (Fin.ext (by simp)) rfl
    have hf2 : (fun p : Fin k × ℕ => (embRest (Fin.castAdd (L - k - 2) p.1), p.2)) =
        (fun p : Fin k × ℕ => (Fin.cast hL.symm (Fin.castAdd (2 + (L - k - 2)) p.1), p.2)) := by
      funext ⟨i, m⟩
      exact Prod.ext (Fin.ext (by simp [embRest, i.isLt])) rfl
    have hf3 : (fun p : Fin (L - k - 2) × ℕ => (embRest (Fin.natAdd k p.1), p.2)) =
        (fun p : Fin (L - k - 2) × ℕ => (Fin.cast hL.symm (Fin.natAdd k (Fin.natAdd 2 p.1)), p.2)) := by
      funext ⟨i, m⟩
      have hnot : ¬ (k + i.1 < k) := by omega
      exact Prod.ext (Fin.ext (by simp [embRest, hnot])) rfl
    have hf4 : ((fun p : Fin (2 + (L - k - 2)) × ℕ => (Fin.cast hL.symm (Fin.natAdd k p.1), p.2)) ∘
          (fun q : Fin (L - k - 2) × ℕ => (Fin.natAdd 2 q.1, q.2))) =
        (fun p : Fin (L - k - 2) × ℕ => (Fin.cast hL.symm (Fin.natAdd k (Fin.natAdd 2 p.1)), p.2)) := rfl
    rw [show ((fun p : Fin (2 + (L - k - 2)) × ℕ => (Fin.cast hL.symm (Fin.natAdd k p.1), p.2)) ∘
          (fun p : Fin 2 × ℕ => (Fin.castAdd (L - k - 2) p.1, p.2))) =
        (fun p : Fin 2 × ℕ => (if p.1 = 0 then (⟨k, by omega⟩ : Fin L) else ⟨k + 1, hk⟩, p.2)) from hf1,
      show ((fun p : Fin (k + (L - k - 2)) × ℕ => (embRest p.1, p.2)) ∘
          (fun p : Fin k × ℕ => (Fin.castAdd (L - k - 2) p.1, p.2))) =
        (fun p : Fin k × ℕ => (Fin.cast hL.symm (Fin.castAdd (2 + (L - k - 2)) p.1), p.2)) from hf2,
      show ((fun p : Fin (k + (L - k - 2)) × ℕ => (embRest p.1, p.2)) ∘
          (fun p : Fin (L - k - 2) × ℕ => (Fin.natAdd k p.1, p.2))) =
        (fun p : Fin (L - k - 2) × ℕ => (Fin.cast hL.symm (Fin.natAdd k (Fin.natAdd 2 p.1)), p.2)) from hf3,
      hf4]
    ring
  rw [hexpand]
  refine Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun t _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ ?_
  exact mul_mem_adjPairSubalg α hk (hT_U2_mem c j) embRest hembRest_disj _

/-- The span `W_L` of the Miura monomials of `L` bosons (`PBWSpan α L`) is contained in the vertex subalgebra `A_k`
(`adjPairSubalg α L k hk`), for every `k` with `k + 1 < L` and every element `α` of a commutative `ℚ`-algebra. -/
theorem PBWSpan_le_adjPairSubalg (α : 𝕜) {L k : ℕ} (hk : k + 1 < L) :
    PBWSpan α L ≤ (adjPairSubalg α L k hk).carrier := by
  rw [PBWSpan, Submodule.span_le]
  rintro v ⟨m, _, rfl⟩
  unfold evalMiuraPBW
  have hfold : ∀ l : List (ℕ × ℕ),
      l.foldr (fun p acc => VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
        (((FreeBosons.T (L := L) (κ := α + 1))^[p.2])
          (FreeBosons.miuraU α L (p.1 + 1))) acc)
        FreeBosons.vac ∈ (adjPairSubalg α L k hk).carrier := by
    intro l
    induction l with
    | nil => exact (adjPairSubalg α L k hk).vac_mem'
    | cons hd tl ih =>
      simp only [List.foldr_cons]
      have hT : ∀ r : ℕ, ∀ u ∈ (adjPairSubalg α L k hk).carrier,
          ((FreeBosons.T (L := L) (κ := α + 1))^[r]) u ∈ (adjPairSubalg α L k hk).carrier := by
        intro r; induction r with
        | zero => intro u hu; exact hu
        | succ r ihr =>
          intro u hu; rw [Function.iterate_succ_apply']
          exact (adjPairSubalg α L k hk).T_mem' (ihr u hu)
      exact (adjPairSubalg α L k hk).prod_mem' (-1)
        (hT hd.2 _ (miuraU_mem_adjPairSubalg α hk (hd.1 + 1))) ih
  exact hfold (wMonList m)

end AdjPairSubalg

end W1Infinity.Fock
