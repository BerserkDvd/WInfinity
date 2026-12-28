module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistBasis
public import W1Infinity.BRST.SpectralFlow.Twist.TwistColumns
public import W1Infinity.BRST.SpectralFlow.Twist.TwistLastLowest
public import W1Infinity.BRST.SpectralFlow.Twist.TwistLowest
public import W1Infinity.BRST.SpectralFlow.Twist.TwistPlainInjective

/-!
# The twist of the projection to the last column is injective modulo the twist data

Let `Ψ` be irrational, `q = 0` and `g` a flow of `n + 1` columns with `IsFlowShape`. The twist of the projection to the
last column and the other columns, `lastTwist : T(A) → A₁ ⊗ T(A')`, is the map of the towers of the projection
`π = lastBase : A → A₁ ⊗ A'` of the reductions, followed by `twistTensorEquiv`. Here `A` is free over the polynomial
algebra `R` of the operators `e_{u,m}` of the twist (`exists_flowBasis_towerPow`), and so is `A₁ ⊗ A'`. The twist is the
top local cohomology at these operators, and a map of free modules has an injective top local cohomology exactly if it
is injective on the socle, that is modulo the ideal `R₊` of the `e_{u,m}`.

* `Twisting.towerDiv_towerPow_eq_ite`, `Twisting.twistTowerBasis_repr_towerDiv`: the vectors `e^{-k} (e^m x)` of the
  tower, and the coordinates of a vector `e^{-(N+1)} y` in the basis `e^{-(k+1)} (b i)`.
* `Twisting.towerMap_injective`: **a map of the towers of two free modules is injective if the map is injective
  modulo the operators of the data**: `f(x) ∈ ∑_j e'_j Y` implies `x ∈ ∑_j e_j X`.
* `Twisting.towerPow_inr_tmul`, `Twisting.commute_towerE_inr`, `Twisting.free_inr`: the data `1 ⊗ D` on a tensor
  product `X ⊗ Y` act on the second factor, and `X ⊗ Y` is free over them if `Y` is.
* `lastTwist_injective`: **the twist of the projection is injective if the projection is injective modulo the
  operators of the twist.**
* `twistColumnMapLast_injective_of_lastTwist`: removing the last column of the line spaces is injective if the twist
  of the projection is injective, for finite bases and a representation `σ₀ ≠ 0` for the last column.
* `mem_iSup_towerE_of_lastBase`: **the projection is injective modulo the operators of the twist**: if `π(x)` lies in
  `A₁ ⊗ R₊A'`, then `x` lies in `R₊A`, for `ρ` of contravariant type and the projection `pr ≠ 0` of the letter split.

*Proof of `towerMap_injective`.* Let `v ≠ 0` have the coordinates `c(k, i)` in the basis `e^{-(k+1)} (b i)`, let `k₀`
be a maximal exponent among them and `x₀ = ∑_i c(k₀, i) b i`. The map sends `e^{-(k+1)} (b i)` to `e'^{-(k+1)} f(b i)`,
and the coordinate of `e'^{-(N+1)} y` at `e'^{-(k+1)} (b' i')` is the coordinate of `y` at `e'^{N-k} (b' i')`. So the
coordinates of the image at `e'^{-(k₀+1)} (b' i')` are the coordinates of `f(x₀)` at `b' i'`, by the maximality of
`k₀`. If the image is zero, `f(x₀) ∈ ∑_j e'_j Y`, so `x₀ ∈ ∑_j e_j X`, and the coordinates of `x₀` at the `b i`
vanish: `c(k₀, i) = 0`, a contradiction.

*Proof of `mem_iSup_towerE_of_lastBase`.* Let `x = [v]` with a closed vector `v` in the Weyl module `V` of `𝔭` with
the letters, which is free over `R`. If `v` lies in the span `R₊V` of the images of the letters of the twist, then
`x ∈ R₊A` (`closedFlowClass_mem_iSup_towerE`: `A ∩ R₊V = R₊A`). Otherwise the lowest component of `v` outside `R₊V`
gives a vector `y` of the Weyl module `columnSpan k` of the column algebra, of a degree `k` above the lowest degree of
the letters, with `y ∉ R₊V` and `Q₀ y ∈ R₊C` for the BRST operator `Q₀` without the character
(`exists_columnSpan_of_lastBase`; this is where `π(x) ∈ A₁ ⊗ R₊A'` enters). This contradicts the injectivity of `Q₀`
modulo `R₊` on `columnSpan k` (`mem_twistLetterRange_of_plainQ`). The three statements are proved in
`TwistClosedRange`, `TwistLastLowest` and `TwistPlainInjective`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Twisting

open W1Infinity.VOA VertexSuperAlgebra

variable {K : Type*} [Field K] [Algebra ℚ K] {V : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]

/-- **The vectors `e^{-k} (e^m x)` of a tower**: `e^{-k}(e^m x) = e^{-(k-m)} x` if `m < k`, and zero otherwise, if the
operators of the data commute. -/
theorem towerDiv_towerPow_eq_ite : ∀ (Ds : List (TwistDatum K V)) (X : BundledSignedModule K V),
    (∀ i j, Commute (towerE Ds X i) (towerE Ds X j)) → ∀ (k m : Fin Ds.length → ℕ) (x : X.carrier),
      towerDiv Ds X k (towerPow Ds X m x) = if ∀ j, m j < k j then towerDiv Ds X (k - m) x else 0
  | [], X, _, k, m, x => by
    rw [ite_eq_left (fun j => j.elim0)]
    simp [towerPow, towerDiv]
  | d :: Ds, X, hcomm, k, m, x => by
    have hc : ∀ j, Commute (X.mod.act d.P d.u) (towerE Ds X j) := fun j => hcomm ⟨0, Nat.succ_pos _⟩ j.succ
    rw [towerDiv_cons, towerPow_cons, mul_apply_eq_comp]
    change towerDiv Ds (twistStep d X) _ (twDiv _ ((X.mod.act d.P d.u ^ _) _) _) = _
    rw [twDiv_pow_apply]
    by_cases h0 : m ⟨0, Nat.succ_pos _⟩ < k ⟨0, Nat.succ_pos _⟩
    · rw [ite_eq_left h0]
      have e1 : twDiv (X.mod.act d.P d.u) (towerPow Ds X (fun j => m j.succ) x)
          (k ⟨0, Nat.succ_pos _⟩ - m ⟨0, Nat.succ_pos _⟩) =
            towerPow Ds (twistStep d X) (fun j => m j.succ)
              (twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩ - m ⟨0, Nat.succ_pos _⟩) x) :=
        (towerPow_twistStepDiv d Ds X hc _ _ x).symm
      rw [e1, towerDiv_towerPow_eq_ite Ds (twistStep d X)
        (fun i j => commute_towerE_twistStep d Ds X (hcomm i.succ j.succ))]
      by_cases h : ∀ j : Fin Ds.length, m j.succ < k j.succ
      · have h' : ∀ j : Fin (d :: Ds).length, m j < k j := fun j => Fin.cases h0 (fun j => h j) j
        rw [ite_eq_left h, ite_eq_left h', towerDiv_cons]
        rfl
      · have h' : ¬ ∀ j : Fin (d :: Ds).length, m j < k j := fun h' => h fun j => h' j.succ
        rw [ite_eq_right h, ite_eq_right h']
        rfl
    · have h' : ¬ ∀ j : Fin (d :: Ds).length, m j < k j := fun h' => h0 (h' _)
      rw [ite_eq_right h0, ite_eq_right h']
      exact map_zero (towerDivLin Ds (twistStep d X) _)

section Injective

variable {Ds : List (TwistDatum K V)} {X : BundledSignedModule K V} {ι : Type*} {b : ι → X.carrier}
  (hc : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j))
  (hb : LinearIndependent K fun kb : (Fin Ds.length → ℕ) × ι => towerPow Ds X kb.1 (b kb.2))
  (hs : Submodule.span K (Set.range fun kb : (Fin Ds.length → ℕ) × ι => towerPow Ds X kb.1 (b kb.2)) = ⊤)
include hc hb hs

/-- **The coordinates of the vector `e^{-(N+1)} y` of the tower** in the basis `e^{-(k+1)} (b i)`: the coordinate of
`y` at `e^{N-k} (b i)` if `k ≤ N`, and zero otherwise. -/
theorem twistTowerBasis_repr_towerDiv (N k : Fin Ds.length → ℕ) (i : ι) (y : X.carrier) :
    (twistTowerBasis hc hb hs).repr (towerDiv Ds X (N + 1) y) (k, i) =
      if k ≤ N then (Module.Basis.mk hb hs.ge).repr y (N - k, i) else 0 := by
  classical
  -- both sides are linear in `y`; compare them on the basis `e^m (b i')`
  let L₁ : X.carrier →ₗ[K] K := (twistTowerBasis hc hb hs).coord (k, i) ∘ₗ towerDivLin Ds X (N + 1)
  let L₂ : X.carrier →ₗ[K] K := if k ≤ N then (Module.Basis.mk hb hs.ge).coord (N - k, i) else 0
  suffices h : L₁ = L₂ by
    have := LinearMap.congr_fun h y
    simp only [L₁, L₂, LinearMap.comp_apply, towerDivLin_apply, Module.Basis.coord_apply] at this
    rw [this]
    split_ifs <;> simp
  refine (Module.Basis.mk hb hs.ge).ext fun mi => ?_
  obtain ⟨m, i'⟩ := mi
  simp only [L₁, L₂, LinearMap.comp_apply, towerDivLin_apply, Module.Basis.mk_apply]
  rw [towerDiv_towerPow_eq_ite Ds X hc]
  have hrepr : ∀ (q q' : (Fin Ds.length → ℕ) × ι), (Finsupp.single q (1 : K)) q' = if q = q' then 1 else 0 :=
    fun q q' => by
      by_cases h : q = q'
      · rw [h, Finsupp.single_eq_same, ite_eq_left rfl]
      · simp [h, Ne.symm h]
  by_cases hm : m ≤ N
  · have hm' := Pi.le_def.mp hm
    have h1 : ∀ j, m j < (N + 1) j := fun j => Nat.lt_succ_of_le (hm' j)
    have h2 : N + 1 - m = (N - m) + 1 := funext fun j => by
      have := hm' j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]
      omega
    rw [ite_eq_left h1, h2, ← twistTowerBasis_apply hc hb hs (N - m, i'), Module.Basis.coord_apply,
      Module.Basis.repr_self, hrepr]
    by_cases hk : k ≤ N
    · have hk' := Pi.le_def.mp hk
      rw [ite_eq_left hk, Module.Basis.coord_apply, ← Module.Basis.mk_apply hb hs.ge (m, i'), Module.Basis.repr_self,
        hrepr]
      have e : ((N - m, i') = (k, i)) ↔ ((m, i') = (N - k, i)) := by
        simp only [Prod.mk.injEq]
        refine ⟨fun ⟨e1, e2⟩ => ⟨funext fun j => ?_, e2⟩, fun ⟨e1, e2⟩ => ⟨funext fun j => ?_, e2⟩⟩
        · have h3 : N j - m j = k j := congrFun e1 j
          have := hm' j
          have := hk' j
          change m j = N j - k j
          omega
        · have h3 : m j = N j - k j := congrFun e1 j
          have := hm' j
          have := hk' j
          change N j - m j = k j
          omega
      exact if_congr e rfl rfl
    · rw [ite_eq_right hk, LinearMap.zero_apply, ite_eq_right]
      intro h
      have e1 := congrArg Prod.fst h
      exact hk (Pi.le_def.mpr fun j => by
        have h3 : N j - m j = k j := congrFun e1 j
        have := hm' j
        omega)
  · have h1 : ¬ ∀ j, m j < (N + 1) j := fun h => hm (Pi.le_def.mpr fun j => Nat.le_of_lt_succ (h j))
    rw [ite_eq_right h1, map_zero]
    split_ifs with hk
    · rw [Module.Basis.coord_apply, ← Module.Basis.mk_apply hb hs.ge (m, i'), Module.Basis.repr_self, hrepr,
        ite_eq_right]
      intro h
      have e1 := congrArg Prod.fst h
      exact hm (Pi.le_def.mpr fun j => by
        have h3 : m j = N j - k j := congrFun e1 j
        omega)
    · rfl

omit hb hs in
/-- The monomials `e^m` with `m ≠ 0` map into the sum of the images of the operators `e_j`. -/
theorem towerPow_mem_iSup_range {m : Fin Ds.length → ℕ} (hm : m ≠ 0) (x : X.carrier) :
    towerPow Ds X m x ∈ ⨆ j, LinearMap.range (towerE Ds X j) := by
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra! h
    exact hm (funext h)
  have e : m = (m - Pi.single j 1) + Pi.single j 1 := funext fun i => by
    by_cases hi : i = j
    · subst hi
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simp [Pi.single_eq_of_ne hi]
  refine Submodule.mem_iSup_of_mem j ⟨towerPow Ds X (m - Pi.single j 1) x, ?_⟩
  show (towerE Ds X j * towerPow Ds X (m - Pi.single j 1)) x = towerPow Ds X m x
  rw [towerPow, towerPow, LinearOPE.mul_ofFn_pow_prod (towerE Ds X) hc j, ← e]

/-- **The coordinates of the sum of the images of the operators `e_j` at the vectors `b i` vanish.** -/
theorem repr_eq_zero_of_mem_iSup_range {x : X.carrier} (hx : x ∈ ⨆ j, LinearMap.range (towerE Ds X j)) (i : ι) :
    (Module.Basis.mk hb hs.ge).repr x (0, i) = 0 := by
  -- the image of `e_j` is spanned by the vectors `e_j e^m (b i') = e^{m + δ_j} (b i')`
  refine (iSup_le (ι := Fin Ds.length) (fun j => ?_) : ⨆ j, LinearMap.range (towerE Ds X j) ≤
    LinearMap.ker ((Module.Basis.mk hb hs.ge).coord (0, i))) hx
  rintro _ ⟨y, rfl⟩
  suffices h : (Module.Basis.mk hb hs.ge).coord (0, i) ∘ₗ towerE Ds X j = 0 from
    LinearMap.congr_fun h y
  refine (Module.Basis.mk hb hs.ge).ext fun mi => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Module.Basis.mk_apply, Module.Basis.coord_apply]
  have e : towerE Ds X j (towerPow Ds X mi.1 (b mi.2)) = towerPow Ds X (mi.1 + Pi.single j 1) (b mi.2) := by
    show (towerE Ds X j * towerPow Ds X mi.1) (b mi.2) = _
    rw [towerPow, towerPow, LinearOPE.mul_ofFn_pow_prod (towerE Ds X) hc j]
  rw [e, ← Module.Basis.mk_apply hb hs.ge (mi.1 + Pi.single j 1, mi.2), Module.Basis.repr_self]
  have hne : (mi.1 + Pi.single j 1, mi.2) ≠ (0, i) := fun h => by
    have := congrFun (congrArg Prod.fst h) j
    simp at this
  simp [Ne.symm hne]

omit hc in
/-- **A vector whose coordinates at the vectors `b i` vanish belongs to the sum of the images of the operators `e_j`.**
-/
theorem mem_iSup_range_of_repr (hc : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j)) {x : X.carrier}
    (hx : ∀ i, (Module.Basis.mk hb hs.ge).repr x (0, i) = 0) : x ∈ ⨆ j, LinearMap.range (towerE Ds X j) := by
  rw [← (Module.Basis.mk hb hs.ge).linearCombination_repr x, Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun mi hmi => Submodule.smul_mem _ _ ?_
  rw [Module.Basis.mk_apply]
  refine towerPow_mem_iSup_range hc (fun h => hmi ?_) _
  obtain ⟨m, i'⟩ := mi
  dsimp only at h
  rw [h]
  exact hx i'

end Injective

section TowerMapInjective

variable {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] (R : V → W → Prop)

/-- **A map of towers of twists of free modules is injective if it is injective modulo the operators of the data.**
Let `X` and `Y` be free over the polynomials in the commuting operators `e_j` of the data, and let the map `f : X → Y`
intertwine the pairs of `R`. If `f(x) ∈ ∑_j e'_j Y` implies `x ∈ ∑_j e_j X`, then the map of the towers is injective.
This is the injectivity of the top local cohomology `H^r_{(e)}(f)`: on the socle it is the map `X/∑ e_j X → Y/∑ e'_j Y`
of `f`. -/
theorem towerMap_injective {Ds : List (TwistDatum K V)} {Ds' : List (TwistDatum K W)}
    {X : BundledSignedModule K V} {Y : BundledSignedModule K W} (f : X.carrier →ₗ[K] Y.carrier)
    (hf : ∀ a b, R a b → ∀ (n : ℤ) v, f (X.mod.act n a v) = Y.mod.act n b (f v))
    (hD : List.Forall₂ (DatumRel R) Ds Ds') {ι ι' : Type*} {b : ι → X.carrier} {b' : ι' → Y.carrier}
    (hcX : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j))
    (hbX : LinearIndependent K fun kb : (Fin Ds.length → ℕ) × ι => towerPow Ds X kb.1 (b kb.2))
    (hsX : Submodule.span K (Set.range fun kb : (Fin Ds.length → ℕ) × ι => towerPow Ds X kb.1 (b kb.2)) = ⊤)
    (hcY : ∀ i j, Commute (towerE Ds' Y i) (towerE Ds' Y j))
    (hbY : LinearIndependent K fun kb : (Fin Ds'.length → ℕ) × ι' => towerPow Ds' Y kb.1 (b' kb.2))
    (hsY : Submodule.span K (Set.range fun kb : (Fin Ds'.length → ℕ) × ι' => towerPow Ds' Y kb.1 (b' kb.2)) = ⊤)
    (hmod : ∀ x : X.carrier, f x ∈ ⨆ j, LinearMap.range (towerE Ds' Y j) →
      x ∈ ⨆ j, LinearMap.range (towerE Ds X j)) :
    Function.Injective (towerMap R Ds Ds' X Y f hf hD) := by
  classical
  -- the exponents on the side of `Y`
  let e : Fin Ds'.length → Fin Ds.length := fun j => j.cast hD.length_eq.symm
  have he : Function.Surjective e := fun j => ⟨j.cast hD.length_eq, Fin.ext rfl⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  set c := (twistTowerBasis hcX hbX hsX).repr v
  have hS : (c.support.image Prod.fst).Nonempty := by
    refine Finset.Nonempty.image ?_ _
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    exact fun h => hne ((twistTowerBasis hcX hbX hsX).repr.injective (h.trans (map_zero _).symm))
  -- an exponent `k₀` that is maximal among the exponents of `v`
  obtain ⟨k₀, hk₀, hmax⟩ := (c.support.image Prod.fst).exists_maximal hS
  have hle : ∀ p ∈ c.support, k₀ ≤ p.1 → p.1 = k₀ := fun p hp h =>
    le_antisymm (hmax (Finset.mem_image_of_mem _ hp) h) h
  set x₀ : X.carrier := ∑ p ∈ c.support.filter (fun p => p.1 = k₀), c p • b p.2
  -- the map of the towers on `v`
  have hF : ∀ p : (Fin Ds.length → ℕ) × ι, towerMap R Ds Ds' X Y f hf hD (twistTowerBasis hcX hbX hsX p) =
      towerDiv Ds' Y (p.1 ∘ e + 1) (f (b p.2)) := fun p => by
    rw [twistTowerBasis_apply, towerMap_towerDiv]
    rfl
  have hv' : towerMap R Ds Ds' X Y f hf hD v = ∑ p ∈ c.support, c p • towerDiv Ds' Y (p.1 ∘ e + 1) (f (b p.2)) := by
    conv_lhs => rw [← (twistTowerBasis hcX hbX hsX).linearCombination_repr v]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, hF]
  -- the coordinates of `f x₀` at the vectors `b' i'` vanish
  have h1 : ∀ i', (Module.Basis.mk hbY hsY.ge).repr (f x₀) (0, i') = 0 := by
    intro i'
    have h2 := congrArg (fun w => (twistTowerBasis hcY hbY hsY).repr w (k₀ ∘ e, i')) hv
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    rw [hv', map_sum, Finsupp.finsetSum_apply] at h2
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, twistTowerBasis_repr_towerDiv, smul_eq_mul] at h2
    rw [← h2, map_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hpk : p.1 = k₀
    · rw [ite_eq_left hpk, hpk, ite_eq_left le_rfl, show k₀ ∘ e - k₀ ∘ e = 0 from funext fun j => Nat.sub_self _]
    · have h3 : ¬ (k₀ ∘ e ≤ p.1 ∘ e) := fun h => hpk (hle p hp (Pi.le_def.mpr fun j => by
        obtain ⟨j', rfl⟩ := he j
        exact Pi.le_def.mp h j'))
      rw [ite_eq_right hpk, ite_eq_right h3, mul_zero]
  -- so `x₀` lies in the sum of the images of the `e_j`, and its coordinates at the `b i` vanish
  have h4 := repr_eq_zero_of_mem_iSup_range hcX hbX hsX (hmod x₀ (mem_iSup_range_of_repr hbY hsY hcY h1))
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk₀
  have h5 := h4 p.2
  have h0 : towerPow Ds X 0 = 1 := by
    simp [towerPow]
  rw [map_sum, Finsupp.finsetSum_apply] at h5
  have h6 : ∀ q ∈ c.support.filter (fun q => q.1 = p.1), ((Module.Basis.mk hbX hsX.ge).repr (c q • b q.2)) (0, p.2) =
      if q = p then c p else 0 := fun q hq => by
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    have hb : b q.2 = Module.Basis.mk hbX hsX.ge (0, q.2) := by
      rw [Module.Basis.mk_apply, h0]
      rfl
    rw [map_smul, hb, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hqp : q = p
    · rw [hqp, ite_eq_left rfl, Finsupp.single_eq_same, mul_one]
    · have hne' : ((0 : Fin Ds.length → ℕ), q.2) ≠ (0, p.2) := fun h => hqp (Prod.ext hq2
        (by simpa using congrArg Prod.snd h))
      rw [ite_eq_right hqp]
      simp [Ne.symm hne']
  rw [Finset.sum_congr rfl h6, Finset.sum_ite_eq' _ p,
    ite_eq_left (show p ∈ c.support.filter (fun q => q.1 = p.1) from Finset.mem_filter.mpr ⟨hp, rfl⟩)] at h5
  exact Finsupp.mem_support_iff.mp hp h5

end TowerMapInjective

/-! ### Towers of twists of tensor products -/

section TensorTowers

open scoped TensorProduct

variable {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]

/-- **The monomials of the data `1 ⊗ D` on `X ⊗ Y`** act on the second factor. -/
theorem towerPow_inr_tmul : ∀ (Ds : List (TwistDatum K W)) (X : BundledSignedModule K V)
    (Y : BundledSignedModule K W) (k : Fin (Ds.map (TwistDatum.inr V)).length → ℕ) (x : X.carrier) (y : Y.carrier),
      towerPow (Ds.map (TwistDatum.inr V)) (X.tensor Y) k (x ⊗ₜ y) =
        x ⊗ₜ towerPow Ds Y (fun j => k (j.cast (List.length_map _).symm)) y
  | [], X, Y, k, x, y => by
    simp only [towerPow]
    rfl
  | d :: Ds, X, Y, k, x, y => by
    show towerPow (TwistDatum.inr V d :: Ds.map (TwistDatum.inr V)) (X.tensor Y) k (x ⊗ₜ y) = _
    rw [towerPow_cons, towerPow_cons]
    change ((X.tensor Y).mod.act (TwistDatum.inr V d).P (TwistDatum.inr V d).u ^ k ⟨0, Nat.succ_pos _⟩)
      (towerPow (Ds.map (TwistDatum.inr V)) (X.tensor Y) (fun j => k j.succ) (x ⊗ₜ y)) =
        x ⊗ₜ (Y.mod.act d.P d.u ^ k ⟨0, Nat.succ_pos _⟩) (towerPow Ds Y _ y)
    rw [towerPow_inr_tmul Ds X Y]
    -- the operator of the first datum acts on the second factor
    have h : ∀ (N : ℕ) (z : Y.carrier), ((X.tensor Y).mod.act (TwistDatum.inr V d).P (TwistDatum.inr V d).u ^ N)
        (x ⊗ₜ z) = x ⊗ₜ (Y.mod.act d.P d.u ^ N) z := fun N => by
      induction N with
      | zero => exact fun z => rfl
      | succ N ih =>
        intro z
        rw [pow_succ', pow_succ']
        change (X.tensor Y).mod.act (TwistDatum.inr V d).P (TwistDatum.inr V d).u
          (((X.tensor Y).mod.act (TwistDatum.inr V d).P (TwistDatum.inr V d).u ^ N) (x ⊗ₜ z)) =
            x ⊗ₜ Y.mod.act d.P d.u ((Y.mod.act d.P d.u ^ N) z)
        rw [ih]
        exact tensor_act_vac_tmul X.sign Y.mod d x _
    rw [h]
    rfl

/-- The operators of the data `1 ⊗ D` on `X ⊗ Y` commute if the operators of `D` commute on `Y`. -/
theorem commute_towerE_inr (Ds : List (TwistDatum K W)) (X : BundledSignedModule K V) (Y : BundledSignedModule K W)
    (hc : ∀ i j, Commute (towerE Ds Y i) (towerE Ds Y j)) (i j : Fin (Ds.map (TwistDatum.inr V)).length) :
    Commute (towerE (Ds.map (TwistDatum.inr V)) (X.tensor Y) i) (towerE (Ds.map (TwistDatum.inr V)) (X.tensor Y) j) :=
  TensorProduct.ext' fun x y => by
    change towerE _ (X.tensor Y) i (towerE _ (X.tensor Y) j (x ⊗ₜ y)) =
      towerE _ (X.tensor Y) j (towerE _ (X.tensor Y) i (x ⊗ₜ y))
    rw [Hook.towerE_map_inr_tmul, Hook.towerE_map_inr_tmul, Hook.towerE_map_inr_tmul, Hook.towerE_map_inr_tmul]
    exact congrArg (x ⊗ₜ ·) (LinearMap.congr_fun ((hc _ _).eq) y)

/-- **The tensor product of a vector space with a module that is free over the operators of the data** is free over
the operators of the data `1 ⊗ D`, on the vectors `c a ⊗ b i`. -/
theorem free_inr {Ds : List (TwistDatum K W)} {X : BundledSignedModule K V} {Y : BundledSignedModule K W}
    {κ ι : Type*} (c : Module.Basis κ K X.carrier) {b : ι → Y.carrier}
    (hb : LinearIndependent K fun kb : (Fin Ds.length → ℕ) × ι => towerPow Ds Y kb.1 (b kb.2))
    (hs : Submodule.span K (Set.range fun kb : (Fin Ds.length → ℕ) × ι => towerPow Ds Y kb.1 (b kb.2)) = ⊤) :
    LinearIndependent K (fun kb : (Fin (Ds.map (TwistDatum.inr V)).length → ℕ) × (κ × ι) =>
        towerPow (Ds.map (TwistDatum.inr V)) (X.tensor Y) kb.1 (c kb.2.1 ⊗ₜ b kb.2.2)) ∧
      Submodule.span K (Set.range fun kb : (Fin (Ds.map (TwistDatum.inr V)).length → ℕ) × (κ × ι) =>
        towerPow (Ds.map (TwistDatum.inr V)) (X.tensor Y) kb.1 (c kb.2.1 ⊗ₜ b kb.2.2)) = ⊤ := by
  let B : Module.Basis (κ × ((Fin Ds.length → ℕ) × ι)) K (X.tensor Y).carrier :=
    c.tensorProduct (Module.Basis.mk hb hs.ge)
  -- the family is the basis `c a ⊗ e^k (b i)`, reindexed
  let φ : (Fin (Ds.map (TwistDatum.inr V)).length → ℕ) × (κ × ι) ≃ κ × ((Fin Ds.length → ℕ) × ι) :=
    { toFun := fun kb => (kb.2.1, (fun j => kb.1 (j.cast (List.length_map _).symm), kb.2.2))
      invFun := fun ak => (fun j => ak.2.1 (j.cast (List.length_map _)), (ak.1, ak.2.2))
      left_inv := fun kb => by simp
      right_inv := fun ak => by simp }
  have hfam : (fun kb : (Fin (Ds.map (TwistDatum.inr V)).length → ℕ) × (κ × ι) =>
      towerPow (Ds.map (TwistDatum.inr V)) (X.tensor Y) kb.1 (c kb.2.1 ⊗ₜ b kb.2.2)) = B ∘ φ := funext fun kb => by
    rw [Function.comp_apply, towerPow_inr_tmul]
    change _ = (c.tensorProduct (Module.Basis.mk hb hs.ge)) (φ kb)
    rw [Module.Basis.tensorProduct_apply, Module.Basis.mk_apply]
    rfl
  rw [hfam, φ.surjective.range_comp]
  exact ⟨B.linearIndependent.comp φ φ.injective, B.span_eq⟩

end TensorTowers

end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf W1Infinity.Fock
open scoped TensorProduct

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {I I₀ J J₀ J₁ J₂ J' : Type} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] [IsEmpty I₀] {p : I → Parity} {p₀ : I₀ → Parity}

section LastTwist

variable {n : ℕ} {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} {g : Fin (n + 1) → ℕ}
  {ρ : GlRep K (rowParity (n := n + 1) p) J} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁}
  {ρ₂ : GlRep K (rowParity (n := n) p) J₂} {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)}
  (h : (ColumnSplit.last p p₀ q).IsLetterSplit ρ ρ₁ ρ₂ pr) [Finite J] [Finite J₁] [Finite J₂]
  (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hg : IsFlowShape q.castSucc g)

include hΨ in
/-- **The twist of the projection to the last column and the other columns is injective**, if `Ψ` is irrational and the
projection is injective modulo the operators of the twist. -/
theorem lastTwist_injective
    (hmod : ∀ x : flowCohomology q.castSucc g Ψ ρ 0, lastBase Ψ h hg x ∈
      ⨆ j, LinearMap.range (Twisting.towerE ((twistData p q Ψ hq (g ∘ Fin.castSucc)).map
        (Twisting.TwistDatum.inr (HookReduction p₀ (0 : Fin 1) Ψ)))
          ((flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁).tensor (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂)) j) →
      x ∈ ⨆ j, LinearMap.range (Twisting.towerE (twistData p q.castSucc Ψ (castSucc_eq_zero hq) g)
        (flowBundled q.castSucc g Ψ ρ) j)) :
    Function.Injective (lastTwist Ψ h hq hg) := by
  obtain ⟨ι, b, -, -, hb, hs, -⟩ := exists_flowBasis_towerPow (castSucc_eq_zero hq) Ψ ρ hg hΨ
  obtain ⟨ι', b', -, -, hb', hs', -⟩ := exists_flowBasis_towerPow hq Ψ ρ₂ hg.castSucc hΨ
  set c := Module.Basis.ofVectorSpace K (flowCohomology (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0)
  have h1 := Twisting.free_inr (V := HookReduction p₀ (0 : Fin 1) Ψ)
    (X := flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁) c hb' hs'
  have hc1 := commute_towerE_twistData (g := g) Ψ ρ (castSucc_eq_zero hq)
  have hc2 := Twisting.commute_towerE_inr (V := HookReduction p₀ (0 : Fin 1) Ψ) _
    (flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁) _
    (commute_towerE_twistData (g := g ∘ Fin.castSucc) Ψ ρ₂ hq)
  have h2 := Twisting.towerMap_injective (LastRel (p₀ := p₀) (Ψ := Ψ))
    (Ds := twistData p q.castSucc Ψ (castSucc_eq_zero hq) g)
    (Ds' := (twistData p q Ψ hq (g ∘ Fin.castSucc)).map (Twisting.TwistDatum.inr (HookReduction p₀ (0 : Fin 1) Ψ)))
    (X := flowBundled q.castSucc g Ψ ρ)
    (Y := (flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁).tensor (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂))
    (lastBase Ψ h hg) (fun _ _ hab m v => lastBase_act Ψ h hg hab m v) (forall₂_lastRel_twistData Ψ h hq)
    (b' := fun ai : _ × ι' => (c ai.1 ⊗ₜ b' ai.2 : ((flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁).tensor
      (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂)).carrier))
    hc1 hb hs hc2 h1.1 h1.2 hmod
  exact (Twisting.twistTensorEquiv _ _ _).injective.comp h2


include hΨ hg in
/-- **The projection to the last column and the other columns is injective modulo the operators of the twist.** Let
`Ψ` be irrational, `g` a flow of `n + 1` columns with `IsFlowShape`, `ρ` of contravariant type and `pr ≠ 0` the
projection of the letter split. If the projection `π(x) ∈ A₁ ⊗ A'` of a vector `x` of the reduction `A` lies in the
sum of the images of the operators `1 ⊗ e_{u,m}` of the twist, then `x` lies in the sum of the images of the operators
`e_{u,m}`. -/
theorem mem_iSup_towerE_of_lastBase {l : YoungDiagram} (hρ : ρ.IsContravariant l) (hpr : pr ≠ 0)
    (x : flowCohomology q.castSucc g Ψ ρ 0) (hx : lastBase Ψ h hg x ∈ ⨆ j, LinearMap.range (Twisting.towerE
      ((twistData p q Ψ hq (g ∘ Fin.castSucc)).map (Twisting.TwistDatum.inr (HookReduction p₀ (0 : Fin 1) Ψ)))
        ((flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁).tensor (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂)) j)) :
    x ∈ ⨆ j, LinearMap.range (Twisting.towerE (twistData p q.castSucc Ψ (castSucc_eq_zero hq) g)
      (flowBundled q.castSucc g Ψ ρ) j) := by
  obtain ⟨v, rfl⟩ := (closedFlowEquiv Ψ ρ hg).surjective x
  rw [closedFlowEquiv_apply] at hx ⊢
  by_cases hR : v.1 ∈ twistLetterRange (castSucc_eq_zero hq) Ψ (g := g) ρ
  · -- `A ∩ R₊V = R₊A`
    exact closedFlowClass_mem_iSup_towerE (castSucc_eq_zero hq) Ψ ρ hΨ hg v.2 hR
  · -- the lowest component outside `R₊V` contradicts the injectivity of `Q₀` modulo `R₊`
    obtain ⟨k₀, k, hk₀, -, hk, y, hy, hyR, hQ⟩ := exists_columnSpan_of_lastBase hq h hΨ hg hρ hpr v.2 hx hR
    exact absurd (mem_twistLetterRange_of_plainQ (castSucc_eq_zero hq) Ψ ρ hρ hk₀ hk hy hQ) hyR

omit [IsEmpty I₀] in
/-- The representative of a class of the reduction of one column is injective. -/
theorem lastRep_injective (ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁) (α : ℕ) :
    Function.Injective (lastRep Ψ ρ₁ α) :=
  Subtype.val_injective.comp (LinearEquiv.ofBijective (closedFlowClass (0 : Fin 1) ![α] Ψ ρ₁)
    ((isFlowShape_one α).closedFlowClass_bijective (0 : Fin 1) Ψ ρ₁)).symm.injective

/-- The operators `σ^r` of a sign are injective. -/
theorem sign_pow_injective {R V' M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V'] [Module R V']
    [VertexSuperAlgebra R V'] [AddCommGroup M] [Module R M] {S : Cohomology.VertexSuperModule R V' M}
    (σ : Cohomology.ModuleSign S) (r : Parity) : Function.Injective (σ.pow r) := by
  intro x y hxy
  have h := congrArg (σ.pow r) hxy
  rw [σ.pow_pow, σ.pow_pow] at h
  cases r
  · exact h
  · exact h

variable (σ : GlRep K p J') (σ₀ : GlRep K p₀ J₀) [Finite J₀] [Finite J'] [Nonempty J₀]

omit hΨ in
/-- **Removing the last column is injective if the twist of the projection is injective**, all bases are finite and the
basis of `σ₀` is not empty. The family of the image of a homomorphism `Φ` is `(R ∘ τ^{|j|} ⊗ 1)(θ(Φ_j))` (`lastFamily`),
where `θ` is the twist of the projection, and the sign operator `τ` and the representative map `R` are injective. -/
theorem twistColumnMapLast_injective_of_lastTwist (hinj : Function.Injective (lastTwist Ψ h hq hg)) :
    Function.Injective (twistColumnMapLast (g := g) hq Ψ h σ σ₀) := by
  intro Φ Φ' hΦ
  have h1 := congrArg (fun z => familyTmul (TensorProduct.mapIncl _ _ z)) hΦ
  simp only [twistColumnMapLast_family hq Ψ h σ σ₀ hg] at h1
  refine Subtype.ext (funext fun j => hinj ?_)
  have h2 := congrFun h1 (Classical.arbitrary J₀, j)
  rw [lastFamily_apply, lastFamily_apply] at h2
  have h3 : Function.Injective (lastRep Ψ ρ₁ (g (Fin.last n)) ∘ₗ
      (flowSign (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0).pow (σ.par j)) :=
    (lastRep_injective ρ₁ (g (Fin.last n))).comp (sign_pow_injective _ _)
  exact Module.Flat.rTensor_preserves_injective_linearMap _ h3 h2

end LastTwist

end W1Infinity.BRST.Hook
