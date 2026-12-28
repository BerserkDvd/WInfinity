module

public import W1Infinity.BRST.Bounds
public import W1Infinity.BRST.CoproductHom
public import W1Infinity.BRST.CornerQuotient
public import W1Infinity.BRST.CosetEven
public import W1Infinity.BRST.Embedding
public import W1Infinity.BRST.GradedCurrents
public import W1Infinity.BRST.Restriction

import W1Infinity.BRST.Hook.HookLimit
import W1Infinity.BRST.LevelLimit
import W1Infinity.BRST.LineSums
import W1Infinity.BRST.OneIndex
import W1Infinity.BRST.OneUpperBound
import W1Infinity.BRST.UpperBound
import W1Infinity.Counit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The cosets are quotients of `W_{1+∞}` by box ideals

Let `Ψ` be irrational, and let `p` be the parities of `n = M + L` indices, `M` of them even and `L` odd. The two
cosets are

* for `N = M` the commutant `cornerCoset p Ψ` of the total currents of `𝔤𝔩(M|L)` in `V^Ψ(𝔤𝔩(M|L)) ⊗ Sb`,
* for `N = M + 1` the commutant `oneCoset p Ψ` of the block `𝔤𝔩(M|L)` in `V^Ψ(𝔤𝔩(M+1|L))`.

Main statements, for `W_{1+∞}` with the parameters `ε₁ = 1`, `ε₂ = -Ψ`, `ε₃ = Ψ - 1`:

* `exists_coset_hom`: there is a surjective homomorphism from `W_{1+∞}` to `cornerCoset p Ψ`. Its kernel is the ideal of
  the box `(L, M, M)`.
* `exists_one_hom`: there is a surjective homomorphism from `W_{1+∞}` to `oneCoset p Ψ`. Its kernel is the ideal of the
  box `(L, M, M + 1)`.

The homomorphisms map `J`, `T`, `V` to the explicit vectors `cosetJ`, `cosetT`, `cosetV` and `oneJ`, `oneT`, `oneV`.

*Proof.* The three explicit vectors belong to the coset. There is a homomorphism `r` from the coset to an algebra `T'`
in which `r(J)`, `r(T)`, `r(V)` are the images of `J`, `T`, `V` under a homomorphism `f : W_{1+∞} → T'` with the
kernel `I_b`, the ideal of the box `b`. The character of `W_{1+∞}/I_b` is the generating function of the plane
partitions that do not contain the box `b`, and this is an upper bound for the character of the coset. So `r` is an
isomorphism from the coset to the image of `f` (`exists_hom_of_bounds`).

* For `N = M` this is an induction on the number of indices. One chooses `r` as the restriction to `𝔤𝔩(n-1) ⊕ 𝔤𝔩(1)`
  (`exists_restriction`), and `f` is the coproduct of the homomorphisms for `n - 1` indices and for one index.
* For `N = M + 1` one chooses `r` as the free field map (`exists_embedding`), and `f` is the coproduct of the
  homomorphism to one free boson and of the homomorphism for `N = M`.

The upper bounds are in `W1Infinity.BRST.UpperBound`, `W1Infinity.BRST.OneUpperBound` (the character of the coset is
bounded by the character of an algebra of invariants) and in `W1Infinity.BRST.LevelLimit`, `W1Infinity.BRST.LineSums`
(the invariants are bounded by plane partitions).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra W1Infinity.Fock VertexSuperAlgebra LinearOPE W1Inf
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I]

/-! ### Half-integral gradings -/

/-- The weight spaces of a universal algebra form a grading by half integers. -/
private theorem weight_isHalfGrading {G : Type*} {D : LinearOPE K G} (w : Weight D) (hs : w.scale = 2) :
    IsHalfGrading w.wtSpace where
  vac_mem := w.vac_mem_wtSpace
  prod_mem := fun hx hy hc => w.prod_mem_wtSpace hx hy (by rw [hs]; exact_mod_cast hc)
  prod_eq_zero := fun hx hy hc => w.prod_eq_zero_of_lt hx hy (by rw [hs]; exact_mod_cast hc)
  indep := by
    have _ : CharZero K := algebraRat.charZero K
    exact (Module.End.eigenspaces_iSupIndep w.energy).comp Nat.cast_injective
  top := w.iSup_wtSpace

/-- The conformal weights of `V^Ψ(𝔤𝔩) ⊗ Sb` form a grading by half integers. -/
private theorem matter_isHalfGrading (p : I → Parity) (Ψ : K) : IsHalfGrading (matterWt p Ψ) := by
  have h := weight_isHalfGrading (matterWeight p Ψ) rfl
  let e := tensorEquiv (glOPE p (Ψ - sdim K p) 1) (pairOPE K p)
  exact
    { vac_mem := ⟨_, h.vac_mem, (toTensor _ _).map_vac⟩
      prod_mem := prod_mem_matterWt
      prod_eq_zero := prod_eq_zero_of_matterWt
      indep := h.indep.map_orderIso (Submodule.orderIsoMapComap e)
      top := by
        change ⨆ n, ((matterWeight p Ψ).wtSpace n).map e.toLinearMap = ⊤
        rw [← Submodule.map_iSup, h.top, Submodule.map_top, LinearEquiv.range] }

omit [Algebra ℚ K] in
private theorem finrank_comap_subtype {V : Type*} [AddCommGroup V] [Module K V] (C A : Submodule K V) :
    Module.finrank K ↥(A.comap C.subtype) = Module.finrank K ↥(C ⊓ A) := by
  rw [← Submodule.finrank_map_subtype_eq C, Submodule.map_comap_subtype]

omit [Algebra ℚ K] in
private theorem finite_comap_subtype {V : Type*} [AddCommGroup V] [Module K V] (C A : Submodule K V)
    [Module.Finite K A] : Module.Finite K ↥(A.comap C.subtype) :=
  Module.Finite.of_injective (LinearMap.codRestrict A (C.subtype ∘ₗ (A.comap C.subtype).subtype) fun x => x.2)
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : A => (z : V)) h))

/-- The spaces of fixed conformal weight in `V^Ψ(𝔤𝔩) ⊗ Sb` have finite dimension. -/
private theorem finite_matterWt (p : I → Parity) (Ψ : K) (w : ℕ) : Module.Finite K (matterWt p Ψ w) := by
  have _ : CharZero K := algebraRat.charZero K
  have h : Module.Finite K ((matterWeight p Ψ).wtSpace w) := (matterWeight p Ψ).finite_wtSpace
    (by rintro (_ | _ | _) <;> exact Nat.succ_pos _) (Nat.succ_pos 1) w
  exact Module.Finite.map _ _

/-! ### The case `N = M` -/

omit [Algebra ℚ K] in
private theorem sdim_succ {n : ℕ} (p : Fin (n + 1) → Parity) :
    sdim K p = sdim K (fun i : Fin n => p i.castSucc) + sdim K fun _ : Unit => p (Fin.last n) := by
  simp only [sdim, Fin.sum_univ_castSucc, Finset.univ_unique, Finset.sum_singleton]

/-- The conclusion for `N = M` from a homomorphism `r` of the coset to an algebra in which `J`, `T`, `V` generate the
quotient of `W_{1+∞}` by the ideal of the box `(L, M, M)`. -/
private theorem exists_coset_hom_of_bounds {Ψ ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
    (hε : LinearIndependent ℚ ![(1 : K), -Ψ]) {n : ℕ} (p : Fin n → Parity) {T' : Type*} [AddCommGroup T']
    [Module K T'] [VertexSuperAlgebra K T'] (f : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) T')
    (hf : LinearMap.ker f.toLinearMap = boxIdeal hε ψ (cosetBox p)) (r : VertexAlgHom K (cornerCoset p Ψ).carrier T')
    (ej : r ⟨_, cosetJ_mem p⟩ = f (J 1 (-Ψ) ψ)) (et : r ⟨_, cosetT_mem p⟩ = f (stress 1 (-Ψ) ψ))
    (ev : r ⟨_, cosetV_mem p⟩ = f (spin3 1 (-Ψ) ψ)) :
    ∃ φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (cornerCoset p Ψ).carrier,
      φ (J 1 (-Ψ) ψ) = ⟨_, cosetJ_mem p⟩ ∧ φ (stress 1 (-Ψ) ψ) = ⟨_, cosetT_mem p⟩ ∧
        φ (spin3 1 (-Ψ) ψ) = ⟨_, cosetV_mem p⟩ ∧
          LinearMap.ker φ.toLinearMap = boxIdeal hε ψ (cosetBox p) ∧ Function.Surjective φ := by
  have hodd : ∀ w, (cornerCoset p Ψ).carrier ⊓ matterWt p Ψ (2 * w + 1) = ⊥ := fun w => by
    have h2 := finrank_cornerCoset_le p hΨ (2 * w + 1)
    rw [pairInv_odd, finrank_bot, Nat.le_zero] at h2
    have h3 := finite_matterWt p Ψ (2 * w + 1)
    have h4 : Module.Finite K ↥((cornerCoset p Ψ).carrier ⊓ matterWt p Ψ (2 * w + 1)) :=
      Submodule.finiteDimensional_of_le inf_le_right
    exact Submodule.finrank_eq_zero.mp h2
  refine exists_hom_of_bounds (commutant_isGrading (matter_isHalfGrading p Ψ) (totalCurrent_hasOPE p Ψ).homog
    (totalCurrent_mem p Ψ) hodd) f r ?_ ?_ ?_ ej et ev hε hf (fun w => ?_) fun w => ?_
  · exact cosetJ_wt p Ψ
  · exact cosetT_wt p Ψ
  · exact cosetV_wt p Ψ
  · have := finite_matterWt p Ψ (2 * w)
    exact finite_comap_subtype _ _
  · exact (finrank_comap_subtype _ _).trans_le ((finrank_cornerCoset_le p hΨ (2 * w)).trans (finrank_pairInv_le p w))

/-- For the empty set of indices every vector is a multiple of the vacuum. -/
private theorem exists_smul_vac_of_isEmpty [IsEmpty I] (p : I → Parity) (Ψ : K) (x : Matter p Ψ) :
    ∃ c : K, c • vac (𝕜 := K) = x := by
  have h : ∀ {G : Type _} [IsEmpty G] (D : LinearOPE K G) (v : D.Voa), ∃ c : K, c • Voa.vac D = v := fun {G} _ D v => by
    have hv : v ∈ Submodule.span K {v | ∃ l : List (G × ℤ), (∀ p ∈ l, p.2 < 0) ∧ v = Voa.word D l} :=
      (Voa.span_word D).ge Submodule.mem_top
    rw [show {v | ∃ l : List (G × ℤ), (∀ p ∈ l, p.2 < 0) ∧ v = Voa.word D l} = {Voa.vac D} by
      ext w
      constructor
      · rintro ⟨l, -, rfl⟩
        cases l with
        | nil => rfl
        | cons x _ => exact isEmptyElim x.1
      · rintro rfl
        exact ⟨[], fun _ h => absurd h List.not_mem_nil, rfl⟩] at hv
    exact Submodule.mem_span_singleton.mp hv
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨c, rfl⟩ := h _ a
    obtain ⟨d, rfl⟩ := h _ b
    exact ⟨c * d, by rw [TensorProduct.smul_tmul_smul]; rfl⟩
  | add x y hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, add_smul _ _ _⟩

private theorem gen_zero_ne_zero (ε₁ ε₂ ψ : K) : J ε₁ ε₂ ψ ≠ 0 := fun h => by
  have h1 : (J ε₁ ε₂ ψ).coeff (Finsupp.single (0, 0) 1) = 0 := by rw [h]; rfl
  rw [show J ε₁ ε₂ ψ = W1Inf.basis (Finsupp.single (0, 0) 1) from rfl, coeff_basis, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

/-- **The case `N = M`.** For irrational `Ψ` the coset is the quotient of `W_{1+∞}(1, -Ψ)` by the ideal of the box
`(L, N, N)`. The level of the current `J` is `ψ = -(N - L)/(Ψ(Ψ - 1))`. -/
theorem exists_coset_hom {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (hε : LinearIndependent ℚ ![(1 : K), -Ψ]) :
    ∀ {n : ℕ} (p : Fin n → Parity) {ψ : K}, ψ = -(sdim K p) / (Ψ * (Ψ - 1)) →
      ∃ φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (cornerCoset p Ψ).carrier,
        φ (J 1 (-Ψ) ψ) = ⟨_, cosetJ_mem p⟩ ∧ φ (stress 1 (-Ψ) ψ) = ⟨_, cosetT_mem p⟩ ∧
          φ (spin3 1 (-Ψ) ψ) = ⟨_, cosetV_mem p⟩ ∧
            LinearMap.ker φ.toLinearMap = boxIdeal hε ψ (cosetBox p) ∧ Function.Surjective φ
  | 0, p, ψ, hψ => by
    obtain rfl : ψ = 0 := by rw [hψ, sdim, Finset.univ_eq_empty, Finset.sum_empty, neg_zero, zero_div]
    have hC : ∀ x : (cornerCoset p Ψ).carrier, ∃ c : K, c • vac (𝕜 := K) = x := fun x => by
      obtain ⟨c, hc⟩ := exists_smul_vac_of_isEmpty p Ψ x.1
      exact ⟨c, Subtype.ext hc⟩
    have hv : vac (𝕜 := K) (V := Matter p Ψ) ≠ 0 := matter_vac_ne_zero Ψ p
    have _ : Nontrivial (cornerCoset p Ψ).carrier := ⟨vac (𝕜 := K), 0, fun h => hv (congrArg Subtype.val h)⟩
    let φ : VertexAlgHom K (W1Inf K 1 (-Ψ) 0) (cornerCoset p Ψ).carrier := lift _ (zero_satisfiesOPE 1 (-Ψ))
    have hJ : φ (J 1 (-Ψ) 0) = 0 := lift_gen _ _ _
    have hT : φ (stress 1 (-Ψ) 0) = 0 := by
      unfold stress
      simp only [map_sub, map_smul, φ.map_prod, φ.map_T, hJ, show φ (gen 1 (-Ψ) 0 1) = 0 from lift_gen _ _ _,
        map_zero, smul_zero, sub_zero]
    have hV : φ (spin3 1 (-Ψ) 0) = 0 := by
      unfold spin3
      simp only [map_sub, map_add, map_smul, φ.map_prod, φ.map_T, hJ, hT, show ∀ s, φ (gen 1 (-Ψ) 0 s) = 0 from
        fun s => lift_gen _ _ _, map_zero, smul_zero, sub_zero, add_zero]
    refine ⟨φ, hJ.trans (Subtype.ext ?_), hT.trans (Subtype.ext ?_), hV.trans (Subtype.ext ?_), ?_, fun x => ?_⟩
    · simp [cosetJ, matterJ']
    · simp [cosetT, matterT']
    · simp [cosetV, matterV']
    · have e : cosetBox p = 0 := by ext i; fin_cases i <;> simp [cosetBox, evenCount, oddCount]
      rw [e]
      refine ker_eq_boxIdeal φ hε (by simp [boxWeight]) ⟨0, rfl⟩ (x := J 1 (-Ψ) 0) ?_ ?_ hJ
      · simpa using J_mem_wt (R := K) (ε₁ := 1) (ε₂ := -Ψ) (ψ := 0)
      · exact gen_zero_ne_zero _ _ _
    · obtain ⟨c, rfl⟩ := hC x
      exact ⟨c • vac (𝕜 := K), by rw [map_smul, φ.map_vac]⟩
  | n + 1, p, ψ, hψ => by
    obtain ⟨φ₁, j₁, t₁, v₁, k₁, -⟩ := exists_coset_hom hΨ hε (fun i : Fin n => p i.castSucc) rfl
    obtain ⟨φ₂, j₂, t₂, v₂, k₂⟩ := exists_matter_line_hom (p (Fin.last n)) hε
    obtain ⟨r, hrJ, hrT, hrV⟩ := exists_restriction p (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ)
    obtain rfl : ψ = -(sdim K fun i : Fin n => p i.castSucc) / (Ψ * (Ψ - 1)) +
        -(sdim K fun _ : Unit => p (Fin.last n)) / (Ψ * (Ψ - 1)) := by
      rw [hψ, sdim_succ]; ring
    have hs : sigma₃ (1 : K) (-Ψ) = -(Ψ * (Ψ - 1)) := by unfold sigma₃ eps₃; ring
    -- the inclusions of the coset and of the even part do not change the kernels
    let f := (cornerCoset (fun i : Fin n => p i.castSucc) Ψ).valHom.comp φ₁
    let g := (evenPart K (Matter (fun _ : Unit => p (Fin.last n)) Ψ)).valHom.comp φ₂
    have hk := ker_superTensorHom_coprod hε ((ker_valHom_comp φ₁).trans k₁) ((ker_valHom_comp φ₂).trans k₂)
    rw [← LevelLimit.cosetBox_succ] at hk
    have ej : f (J 1 (-Ψ) _) = cosetJ _ Ψ := congrArg Subtype.val j₁
    have et : f (stress 1 (-Ψ) _) = cosetT _ Ψ := congrArg Subtype.val t₁
    have ev : f (spin3 1 (-Ψ) _) = cosetV _ Ψ := congrArg Subtype.val v₁
    have ej' : g (J 1 (-Ψ) _) = cosetJ _ Ψ := j₂
    have et' : g (stress 1 (-Ψ) _) = cosetT _ Ψ := t₂
    have ev' : g (spin3 1 (-Ψ) _) = cosetV _ Ψ := v₂
    refine exists_coset_hom_of_bounds hΨ hε p ((superTensorHom f g).comp (coprod 1 (-Ψ) _ _)) hk r ?_ ?_ ?_
    · refine (hrJ _ rfl).trans ((superTensorHom_coprod_J f g).trans ?_).symm
      rw [ej, ej']
    · refine (hrT _ rfl).trans ((superTensorHom_coprod_stress f g).trans ?_).symm
      rw [ej, ej', et, et', hs]
    · refine (hrV _ rfl).trans ((superTensorHom_coprod_spin3 f g).trans ?_).symm
      rw [ej, ej', et, et', ev, ev', hs]

/-! ### The case `N = M + 1` -/

omit [DecidableEq I] in
/-- The box of the case `N = M + 1` is the sum of the box of one boson of the third kind and of the box of the case
`N = M`. -/
private theorem oneBox_eq (p : I → Parity) : oneBox p = ![0, 0, 1] + cosetBox p := by
  ext i
  fin_cases i <;> simp [oneBox, cosetBox, add_comm]

/-- **The case `N = M + 1`.** For irrational `Ψ` the coset is the quotient of `W_{1+∞}(1, -Ψ)` by the ideal of the box
`(L, M, M + 1)`. The level of the current `J` is `ψ = 1/Ψ - (M - L)/(Ψ(Ψ - 1))`. -/
theorem exists_one_hom {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (hε : LinearIndependent ℚ ![(1 : K), -Ψ])
    {n : ℕ} (p : Fin n → Parity) {ψ : K} (hψ : ψ = Ψ⁻¹ + -(sdim K p) / (Ψ * (Ψ - 1))) :
      ∃ φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (oneCoset p Ψ).carrier,
        φ (J 1 (-Ψ) ψ) = ⟨_, oneJ_mem p⟩ ∧ φ (stress 1 (-Ψ) ψ) = ⟨_, oneT_mem p⟩ ∧
          φ (spin3 1 (-Ψ) ψ) = ⟨_, oneV_mem p⟩ ∧
            LinearMap.ker φ.toLinearMap = boxIdeal hε ψ (oneBox p) ∧ Function.Surjective φ := by
  subst hψ
  have h0 := ne_zero_of_irrational hΨ
  obtain ⟨φ₂, j₂, t₂, v₂, k₂, -⟩ := exists_coset_hom hΨ hε p rfl
  obtain ⟨φ₁, j₁, t₁, v₁, k₁⟩ := exists_boson_hom hε
  obtain ⟨r, -, hrJ, hrT, hrV⟩ := exists_embedding p h0 (ne_one_of_irrational hΨ) (boson_hasOPE (κ := Ψ⁻¹))
  have hs : sigma₃ (1 : K) (-Ψ) = -(Ψ * (Ψ - 1)) := by unfold sigma₃ eps₃; ring
  let g := (cornerCoset p Ψ).valHom.comp φ₂
  have hk := ker_superTensorHom_coprod hε k₁ ((ker_valHom_comp φ₂).trans k₂)
  rw [← oneBox_eq] at hk
  have ej : g (J 1 (-Ψ) _) = cosetJ _ Ψ := congrArg Subtype.val j₂
  have et : g (stress 1 (-Ψ) _) = cosetT _ Ψ := congrArg Subtype.val t₂
  have ev : g (spin3 1 (-Ψ) _) = cosetV _ Ψ := congrArg Subtype.val v₂
  -- the weights of the coset
  let w := glWeight (oneParity p) (Ψ - sdim K (oneParity p)) (1 : K)
  have hgr : IsHalfGrading w.wtSpace := weight_isHalfGrading w rfl
  have hfin : ∀ m, Module.Finite K (w.wtSpace m) := fun m => by
    have _ : CharZero K := algebraRat.charZero K
    exact w.finite_wtSpace (fun _ => Nat.succ_pos 1) (Nat.succ_pos 1) m
  have hodd : ∀ m, (oneCoset p Ψ).carrier ⊓ w.wtSpace (2 * m + 1) = ⊥ := fun m => by
    rw [Weight.wtSpace_odd rfl fun _ => dvd_refl 2, inf_bot_eq]
  have hwt : ∀ x : Fin n × Fin n, curr (oneParity p) (Ψ - sdim K (oneParity p)) 1 (some x.1, some x.2) ∈ w.wtSpace 2 :=
    fun x => w.mem_wtSpace.mpr (w.energy_gen _)
  refine exists_hom_of_bounds (commutant_isGrading hgr (oneCurr_hasOPE p Ψ).homog hwt hodd)
    ((superTensorHom φ₁ g).comp (coprod 1 (-Ψ) _ _)) (r.comp (oneCoset p Ψ).valHom) ?_ ?_ ?_ ?_ ?_ ?_ hε hk
    (fun m => ?_) fun m => ?_
  · exact oneJ_wt p Ψ
  · exact oneT_wt p Ψ
  · exact oneV_wt p Ψ
  · refine hrJ.trans ((superTensorHom_coprod_J φ₁ g).trans ?_).symm
    rw [ej, j₁]
  · refine hrT.trans ((superTensorHom_coprod_stress φ₁ g).trans ?_).symm
    rw [ej, et, hs, j₁, t₁]
  · refine hrV.trans ((superTensorHom_coprod_spin3 φ₁ g).trans ?_).symm
    rw [ej, et, ev, hs, j₁, t₁, v₁]
  · have := hfin (2 * m)
    exact finite_comap_subtype _ _
  · exact (finrank_comap_subtype _ _).trans_le
      ((finrank_oneCoset_le p hΨ (2 * m)).trans (Hook.finrank_hookInv_le p m).2)

end W1Infinity.BRST
