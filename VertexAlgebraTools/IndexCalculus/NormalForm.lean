module

public import VertexAlgebraTools.IndexCalculus.Realization

/-!
# The calculus for operator products: the normal form is correct

The main statement is `Realization.norm_sound`: for every realization of the signature, the normal form `norm` of a
sum of terms has the same value as the sum. So a sum of terms is zero if its normal form is empty, and this can be
checked by a computation. The result holds for all index sets, in particular for `𝔤𝔩(M|L)` with all `M` and `L`.

*Proof.* Every step of the algorithm in `VertexAlgebraTools.IndexCalculus.Algorithm` preserves the value. The steps are

* the elimination of a delta that contains a bound label,
* the replacement of a closed loop, `∑_a (-1)^{|a|} = d`,
* the renaming of bound labels (`Realization.renT_sound`),
* the exchange of two neighbouring operators, where the terms from the commutator are added
  (`Realization.swapT_sound`).
-/

@[expose] public section

namespace VertexAlgebraTools.IndexCalculus

open VertexSuperAlgebra

variable {K M 𝕀 : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup M] [Module K M] [VertexSuperAlgebra K M]
  [Fintype 𝕀] [DecidableEq 𝕀] {S : Sig} (R : Realization S K M 𝕀)

namespace Realization

/-! ### Elimination of a delta -/

omit [Fintype 𝕀] [Algebra ℚ K] in
private theorem findDelta_dlt {t : Term} (φ : ℕ → Ix 𝕀) : ∀ {L M : List (ℕ × ℕ)} {a b : ℕ},
    findDelta t L = some (M, a, b) →
    dlt K φ L = (if φ a = φ b then (1 : K) else 0) * dlt K φ M ∧ (a = b ∨ isBound t b = true)
  | [], M, a, b, h => by simp [findDelta] at h
  | (x, y) :: L, M, a, b, h => by
    unfold findDelta at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨dlt_cons _ _ _, h1⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨(dlt_cons _ _ _).trans ?_, Or.inr h2⟩
      simp only [eq_comm]
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨M', a', b'⟩, h3, h4⟩ := h
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl, rfl⟩ := h4
      obtain ⟨h5, h6⟩ := findDelta_dlt φ h3
      refine ⟨?_, h6⟩
      rw [dlt_cons, h5, dlt_cons]; ring

omit [Fintype 𝕀] [DecidableEq 𝕀] in
private theorem comp_sub1 (ψ : ℕ → Ix 𝕀) (a b : ℕ) : ψ ∘ sub1 a b = Function.update ψ b (ψ a) := by
  funext x
  unfold sub1
  by_cases h : x = b
  · subst h; simp
  · simp [h]

private theorem elimT_tv0 (ψ : ℕ → Ix 𝕀) (t : Term) (dl : List (ℕ × ℕ)) (a b : ℕ) :
    R.tv0 ψ (elimT t dl a b) = R.tv0 (Function.update ψ b (ψ a)) { t with dl := dl } := by
  unfold tv0 elimT
  rw [← comp_sub1, sgn_subL, dlt_subL, wv_subO]

/-- **Elimination of a delta**: if `b` is a bound label, then the delta of `a` and `b` replaces `b` by `a`. -/
private theorem elimT_sound {ctx : List (ℕ × ℕ)} {ρ : ℕ → Ix 𝕀} (hρ : Fits R.so ctx ρ) {t : Term} (hl : LabOK t.lab)
    {dl : List (ℕ × ℕ)} {a b s : ℕ}
    (hd : ∀ φ : ℕ → Ix 𝕀, dlt K φ t.dl = (if φ a = φ b then (1 : K) else 0) * dlt K φ dl) (hab : a ≠ b)
    (ha : srtOf (t.lab ++ ctx) a = some s) (hb : srtOf t.lab b = some s) : R.tv ρ t = R.tv ρ (elimT t dl a b) := by
  have hbm : (b, s) ∈ t.lab := srtOf_mem hb
  have e1 : ∀ φ, R.tv0 φ t = if φ a = φ b then R.tv0 φ { t with dl := dl } else 0 := by
    intro φ
    unfold tv0
    rw [hd]
    split_ifs with h <;> simp
  unfold tv
  rw [Finset.sum_congr rfl fun φ _ => e1 φ, ← Finset.sum_filter]
  have hlab : ∀ x : ℕ × ℕ, x ∈ (elimT t dl a b).lab ↔ x ∈ t.lab ∧ x.1 ≠ b := by
    intro x; unfold elimT; simp
  refine Finset.sum_bij' (fun φ _ => Function.update φ b (ρ b)) (fun ψ _ => Function.update ψ b (ψ a)) ?_ ?_ ?_ ?_ ?_
  · intro φ hφ
    rw [Finset.mem_filter, mem_Env] at hφ
    rw [mem_Env]
    refine ⟨fun x hx => ?_, fun l hl' => ?_⟩
    · obtain ⟨h1, h2⟩ := (hlab x).mp hx
      rw [Function.update_of_ne h2]; exact hφ.1.1 x h1
    · by_cases h : l = b
      · subst h; simp
      · rw [Function.update_of_ne h]
        exact hφ.1.2 l fun x hx e => hl' x ((hlab x).mpr ⟨hx, fun e2 => h (e ▸ e2)⟩) e
  · intro ψ hψ
    have hψ' := hψ
    rw [mem_Env] at hψ
    have hva : ∃ i, ψ a = .idx i ∧ R.so i = s := by
      rcases srtOf_append ha with h | ⟨h1, h2⟩
      · exact hψ.1 (a, s) ((hlab _).mpr ⟨h, hab⟩)
      · rw [hψ.2 a fun x hx => h1 x ((hlab x).mp hx).1]; exact hρ.2.2 _ h2
    rw [Finset.mem_filter, mem_Env]
    refine ⟨⟨fun x hx => ?_, fun l hl' => ?_⟩, by simp [hab]⟩
    · by_cases h : x.1 = b
      · have : x.2 = s := nodup_unique hl.1 (x := b) (by rw [← h]; exact hx) hbm
        rw [h, Function.update_self, this]; exact hva
      · rw [Function.update_of_ne h]; exact hψ.1 x ((hlab x).mpr ⟨hx, h⟩)
    · have h : l ≠ b := fun e => hl' (b, s) hbm e.symm
      rw [Function.update_of_ne h]
      exact hψ.2 l fun x hx => hl' x ((hlab x).mp hx).1
  · intro φ hφ
    rw [Finset.mem_filter] at hφ
    funext x
    by_cases h : x = b
    · subst h; simp [hab, hφ.2]
    · simp [h]
  · intro ψ hψ
    rw [mem_Env] at hψ
    funext x
    by_cases h : x = b
    · subst h
      rw [Function.update_self]
      exact (hψ.2 x fun y hy => ((hlab y).mp hy).2).symm
    · simp [h]
  · intro φ hφ
    rw [Finset.mem_filter] at hφ
    rw [elimT_tv0]
    congr 1
    funext x
    by_cases h : x = b
    · subst h; simp [hab, hφ.2]
    · simp [h]

/-- A delta of two labels of different sorts is zero. -/
private theorem elimT_zero {ctx : List (ℕ × ℕ)} {ρ : ℕ → Ix 𝕀} (hρ : Fits R.so ctx ρ) {t : Term}
    {dl : List (ℕ × ℕ)} {a b s s' : ℕ}
    (hd : ∀ φ : ℕ → Ix 𝕀, dlt K φ t.dl = (if φ a = φ b then (1 : K) else 0) * dlt K φ dl)
    (ha : srtOf (t.lab ++ ctx) a = some s) (hb : srtOf t.lab b = some s') (hs : s ≠ s') : R.tv ρ t = 0 := by
  unfold tv
  refine Finset.sum_eq_zero fun φ hφ => ?_
  obtain ⟨i, hi, hi'⟩ := value_of_srtOf hφ hρ ha
  obtain ⟨j, hj, hj'⟩ := (mem_Env.mp hφ).1 _ (srtOf_mem hb)
  have : φ a ≠ φ b := by
    rw [hi]; change _ ≠ φ (b, s').1; rw [hj]
    intro e; injection e with e; exact hs (by rw [← hi', e, hj'])
  unfold tv0
  rw [hd, ite_eq_right this]; simp

/-! ### Remaining deltas -/

omit [Fintype 𝕀] [DecidableEq 𝕀] in
private theorem comp_sub1_eq {φ : ℕ → Ix 𝕀} {a b : ℕ} (h : φ a = φ b) : φ ∘ sub1 a b = φ := by
  funext x
  change φ (sub1 a b x) = φ x
  unfold sub1
  split_ifs with e
  · rw [h, e]
  · rfl

omit [Fintype 𝕀] [Algebra ℚ K] in
private theorem dlt_filter {φ : ℕ → Ix 𝕀} {x : ℕ × ℕ} (h : φ x.1 = φ x.2) (L : List (ℕ × ℕ)) :
    dlt K φ (L.filter (· ≠ x)) = dlt K φ L := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    rw [List.filter_cons]
    split_ifs with e
    · rw [dlt_cons, dlt_cons, ih]
    · have : y = x := by simpa using e
      rw [this, dlt_cons, ite_eq_left h, one_mul, ih]

omit [Fintype 𝕀] [Algebra ℚ K] in
private theorem dlt_zero {φ : ℕ → Ix 𝕀} {x : ℕ × ℕ} (h : φ x.1 ≠ φ x.2) {L : List (ℕ × ℕ)} (hx : x ∈ L) :
    dlt K φ L = 0 := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    rw [dlt_cons]
    rcases List.mem_cons.mp hx with e | hx
    · rw [← e, ite_eq_right h, zero_mul]
    · rw [ih hx, mul_zero]

private theorem freeSub1_tv0 (φ : ℕ → Ix 𝕀) (x : ℕ × ℕ) (t : Term) : R.tv0 φ (freeSub1 x t) = R.tv0 φ t := by
  unfold freeSub1
  split_ifs with hx
  · have e : (φ (min x.1 x.2) = φ (max x.1 x.2)) ↔ φ x.1 = φ x.2 := by
      rcases le_total x.1 x.2 with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, eq_comm]
    unfold tv0
    by_cases h : φ x.1 = φ x.2
    · rw [sgn_subL, wv_subO, comp_sub1_eq (e.mpr h), dlt_cons, ite_eq_left (e.mpr h), one_mul, dlt_filter h]
    · rw [dlt_cons, ite_eq_right (fun h2 => h (e.mp h2)), dlt_zero h hx]; simp
  · rfl

private theorem freeSub_tv0 (φ : ℕ → Ix 𝕀) (t : Term) : R.tv0 φ (freeSub t) = R.tv0 φ t := by
  unfold freeSub
  induction t.dl with
  | nil => rfl
  | cons x L ih => rw [List.foldr_cons, freeSub1_tv0, ih]

omit [Fintype 𝕀] [DecidableEq 𝕀] in
private theorem freeSub_lab (t : Term) : (freeSub t).lab = t.lab := by
  unfold freeSub
  induction t.dl with
  | nil => rfl
  | cons x L ih =>
    rw [List.foldr_cons]
    unfold freeSub1
    split_ifs
    · exact ih
    · exact ih

/-- Substitutions with the help of the remaining deltas do not change the value. -/
private theorem freeSub_sound (ρ : ℕ → Ix 𝕀) (t : Term) : R.tv ρ (freeSub t) = R.tv ρ t := by
  unfold tv; rw [freeSub_lab]; exact Finset.sum_congr rfl fun φ _ => R.freeSub_tv0 φ t

/-! ### Closed loops -/

/-- **A closed loop**: a bound label `x` that occurs only in the sign `(-1)^{|x|}` gives the superdimension. -/
private theorem loop_sound {ctx : List (ℕ × ℕ)} {ρ : ℕ → Ix 𝕀} (hρ : Fits R.so ctx ρ) {t : Term} (hl : LabOK t.lab)
    {x s : ℕ} (hx : (x, s) ∈ t.lab) (ho : occurs t x = false)
    (hq : (sgNorm t.sg).filter (fun y => y.1 = x || y.2 = x) = [(x, x)]) :
    R.tv ρ t = R.tv ρ
      { t with
        cf := Poly.mul (S.dv s) t.cf, sg := (sgNorm t.sg).filter (fun y => !(y.1 = x || y.2 = x)),
        lab := t.lab.filter fun y => y.1 ≠ x } := by
  set q := sgNorm t.sg with hqdef
  set t' : Term :=
    { t with
      cf := t.cf, sg := q.filter (fun y => !(y.1 = x || y.2 = x)), lab := t.lab.filter fun y => y.1 ≠ x } with ht'
  -- the labels of `t'` are different from `x`
  have hu : ∀ l ∈ used t', l ≠ x := by
    intro l hl2 e
    subst e
    unfold occurs at ho
    rw [Bool.or_eq_false_iff, List.any_eq_false, List.any_eq_false] at ho
    unfold used at hl2
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl2
    rcases hl2 with (⟨y, hy, h⟩ | ⟨y, hy, h⟩) | ⟨o, ho2, h⟩
    · have h2 := (List.mem_filter.mp hy).2
      rcases h with h | h <;> simp [← h] at h2
    · have h2 := ho.2 y hy
      rcases h with h | h <;> simp [← h] at h2
    · have h2 := ho.1 o ho2
      rcases h with h | h <;> simp [← h] at h2
  have hs : ∀ φ : ℕ → Ix 𝕀, signValue R.pa K φ q = sg1 R.pa K φ (x, x) *
      signValue R.pa K φ (q.filter (fun y => !(y.1 = x || y.2 = x))) := by
    intro φ
    have h1 : ∀ L : List (ℕ × ℕ), signValue R.pa K φ L = signValue R.pa K φ (L.filter (fun y => y.1 = x || y.2 = x)) *
        signValue R.pa K φ (L.filter (fun y => !(y.1 = x || y.2 = x))) := by
      intro L
      induction L with
      | nil => simp
      | cons y L ih =>
        rw [sgn_cons, List.filter_cons, List.filter_cons, ih]
        by_cases h : (y.1 = x || y.2 = x) = true
        · rw [ite_eq_left h, ite_eq_right (by simp [h]), sgn_cons]; ring
        · rw [ite_eq_right h, ite_eq_left (by simpa using h), sgn_cons]; ring
    rw [h1 q, hq, sgn_cons, sgn_nil, mul_one]
  have hv : ∀ φ ∈ Env R.so t.lab ρ, R.tv0 φ t = sg1 R.pa K φ (x, x) • R.tv0 φ t' := by
    intro φ hφ
    obtain ⟨h0, h1⟩ := env_zero_one hl hφ hρ
    unfold tv0
    rw [← sgn_sgNorm h0 h1 t.sg, ← hqdef, hs, smul_smul]
    congr 1; ring
  -- split off the sum over the values of `x`
  have hlab : ∀ y : ℕ × ℕ, y ∈ t'.lab ↔ y ∈ t.lab ∧ y.1 ≠ x := by intro y; rw [ht']; simp
  have hsum : ∑ p ∈ Env R.so t'.lab ρ ×ˢ (Finset.univ.filter fun i => R.so i = s),
      (if R.pa p.2 then (-1 : K) else 1) • R.tv0 p.1 t' = R.tv ρ t := by
    unfold tv
    rw [Finset.sum_congr rfl hv]
    refine Finset.sum_nbij (fun p => Function.update p.1 x (.idx p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨ψ, i⟩ hp
      rw [Finset.mem_product, Finset.mem_filter, mem_Env] at hp
      obtain ⟨hψ, -, hi⟩ := hp
      rw [mem_Env]
      refine ⟨fun y hy => ?_, fun l hl' => ?_⟩
      · by_cases h : y.1 = x
        · have : y.2 = s := nodup_unique hl.1 (x := x) (by rw [← h]; exact hy) hx
          exact ⟨i, by rw [h]; simp, by rw [this]; exact hi⟩
        · rw [Function.update_of_ne h]; exact hψ.1 y ((hlab y).mpr ⟨hy, h⟩)
      · have h : l ≠ x := fun e => hl' _ hx e.symm
        rw [Function.update_of_ne h]
        exact hψ.2 l fun y hy => hl' y ((hlab y).mp hy).1
    · rintro ⟨ψ, i⟩ hp ⟨ψ', i'⟩ hp' h
      rw [Finset.mem_coe, Finset.mem_product, mem_Env] at hp hp'
      simp only at h
      have h1 : i = i' := by
        have := congrFun h x
        rw [Function.update_self, Function.update_self] at this
        injection this
      refine Prod.ext ?_ h1
      funext l
      by_cases e : l = x
      · subst e
        rw [hp.1.2 l fun y hy => ((hlab y).mp hy).2, hp'.1.2 l fun y hy => ((hlab y).mp hy).2]
      · have := congrFun h l
        rwa [Function.update_of_ne e, Function.update_of_ne e] at this
    · intro φ hφ
      rw [Finset.mem_coe, mem_Env] at hφ
      obtain ⟨i, h1, h2⟩ := hφ.1 _ hx
      refine ⟨(Function.update φ x (ρ x), i), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, mem_Env]
        dsimp only
        refine ⟨⟨fun y hy => ?_, fun l hl' => ?_⟩, Finset.mem_univ _, h2⟩
        · obtain ⟨h3, h4⟩ := (hlab y).mp hy
          rw [Function.update_of_ne h4]; exact hφ.1 y h3
        · by_cases e : l = x
          · subst e; simp
          · rw [Function.update_of_ne e]
            exact hφ.2 l fun y hy e2 => hl' y ((hlab y).mpr ⟨hy, fun e3 => e (e2 ▸ e3)⟩) e2
      · simp only at h1 ⊢
        rw [Function.update_idem, ← h1, Function.update_eq_self]
    · rintro ⟨ψ, i⟩ hp
      have e1 : sg1 R.pa K (Function.update ψ x (Ix.idx i)) (x, x) = if R.pa i then (-1 : K) else 1 := by
        unfold sg1; simp [Ix.par]
      rw [e1]
      congr 1
      exact R.tv0_congr fun l hl' => (Function.update_of_ne (hu l hl') _ _).symm
  rw [← hsum, Finset.sum_product]
  unfold tv
  refine Finset.sum_congr rfl fun ψ _ => ?_
  dsimp only
  rw [← Finset.sum_smul, ← R.dims]
  unfold tv0
  rw [smul_smul, ev_mul]
  congr 1; ring

/-! ### Renaming of the bound labels -/

/-- **Renaming** the bound labels does not change the value. -/
theorem renT_sound {ρ : ℕ → Ix 𝕀} {t : Term} {f : ℕ → ℕ} (hf : ∀ x, isBound t x = false → f x = x)
    (h : renOK t f = true) : R.tv ρ (renT f t) = R.tv ρ t := by
  unfold renOK at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hn, h2⟩ := h
  replace hn := of_decide_eq_true hn
  have hb : ∀ x, isBound t x = true ↔ ∃ y ∈ t.lab, y.1 = x := by intro x; unfold isBound; simp
  have hfree : ∀ y ∈ t.lab, ∀ x ∈ used t, isBound t x = false → x ≠ f y.1 := by
    intro y hy x hx hxb
    have := h2 y hy
    rw [Bool.and_eq_true, List.all_eq_true] at this
    have := this.2 x hx
    rw [hxb] at this
    simpa using this
  have hinj : ∀ y ∈ t.lab, ∀ y' ∈ t.lab, f y.1 = f y'.1 → y = y' :=
      fun y hy y' hy' e => List.inj_on_of_nodup_map hn hy hy' e
  have hv : ∀ ψ, R.tv0 ψ (renT f t) = R.tv0 (ψ ∘ f) t := by
    intro ψ
    unfold tv0 renT
    rw [sgn_subL, dlt_subL, wv_subO]
  have hlab : ∀ y : ℕ × ℕ, y ∈ (renT f t).lab ↔ ∃ x ∈ t.lab, (f x.1, x.2) = y := by intro y; unfold renT; simp
  unfold tv
  rw [Finset.sum_congr rfl fun ψ _ => hv ψ]
  refine Finset.sum_nbij (fun ψ l => if isBound t l then ψ (f l) else ρ l) ?_ ?_ ?_ ?_
  · intro ψ hψ
    rw [mem_Env] at hψ ⊢
    refine ⟨fun y hy => ?_, fun l hl => ?_⟩
    · rw [ite_eq_left ((hb _).mpr ⟨y, hy, rfl⟩)]
      exact hψ.1 (f y.1, y.2) ((hlab _).mpr ⟨y, hy, rfl⟩)
    · rw [ite_eq_right]
      rw [hb]; rintro ⟨y, hy, e⟩; exact hl y hy e
  · intro ψ hψ ψ' hψ' e
    rw [Finset.mem_coe, mem_Env] at hψ hψ'
    funext m
    by_cases hm : ∃ y ∈ t.lab, f y.1 = m
    · obtain ⟨y, hy, rfl⟩ := hm
      have := congrFun e y.1
      simp only at this
      rwa [ite_eq_left ((hb _).mpr ⟨y, hy, rfl⟩), ite_eq_left ((hb _).mpr ⟨y, hy, rfl⟩)] at this
    · have h3 : ∀ x ∈ (renT f t).lab, x.1 ≠ m := by
        intro x hx e2
        obtain ⟨y, hy, rfl⟩ := (hlab x).mp hx
        exact hm ⟨y, hy, e2⟩
      rw [hψ.2 m h3, hψ'.2 m h3]
  · intro φ hφ
    rw [Finset.mem_coe, mem_Env] at hφ
    classical
    refine ⟨fun m => if hm : ∃ y ∈ t.lab, f y.1 = m then φ (Classical.choose hm).1 else ρ m, ?_, ?_⟩
    · rw [Finset.mem_coe, mem_Env]
      refine ⟨fun x hx => ?_, fun l hl => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := (hlab x).mp hx
        have hm : ∃ y' ∈ t.lab, f y'.1 = f y.1 := ⟨y, hy, rfl⟩
        have e := Classical.choose_spec hm
        have e2 := hinj _ e.1 _ hy e.2
        simp only [dite_eq_left hm, e2]
        exact hφ.1 y hy
      · have hm : ¬ ∃ y ∈ t.lab, f y.1 = l := by
          rintro ⟨y, hy, e⟩
          exact hl (f y.1, y.2) ((hlab _).mpr ⟨y, hy, rfl⟩) e
        simp only [dite_eq_right hm]
    · funext l
      by_cases hl : isBound t l = true
      · obtain ⟨y, hy, rfl⟩ := (hb l).mp hl
        have hm : ∃ y' ∈ t.lab, f y'.1 = f y.1 := ⟨y, hy, rfl⟩
        have e := Classical.choose_spec hm
        have e2 := hinj _ e.1 _ hy e.2
        simp only [hl, ↓reduceIte, dite_eq_left hm, e2]
      · simp only [hl, Bool.false_eq_true, ↓reduceIte]
        exact (hφ.2 l fun x hx e => hl ((hb l).mpr ⟨x, hx, e⟩)).symm
  · intro ψ hψ
    rw [mem_Env] at hψ
    refine R.tv0_congr fun l hl => ?_
    change ψ (f l) = _
    split_ifs with hlb
    · rfl
    · have hlb' : isBound t l = false := by simpa using hlb
      rw [hf l hlb']
      refine hψ.2 l fun x hx e => ?_
      obtain ⟨y, hy, rfl⟩ := (hlab x).mp hx
      exact hfree y hy l hl hlb' e.symm

/-! ### Normal form -/

private theorem signT_tv0 {φ : ℕ → Ix 𝕀} (h0 : φ 0 = .none) (h1 : φ 1 = .unit) (t : Term) :
    R.tv0 φ (signT t) = R.tv0 φ t := by
  have h := sgn_sgNorm (K := K) (pa := R.pa) h0 h1 t.sg
  unfold signT
  split
  · rename_i L e
    rw [e, sgn_cons] at h
    have h3 : sg1 R.pa K φ (1, 1) = -1 := by unfold sg1; simp [h1, Ix.par]
    rw [h3] at h
    unfold tv0
    rw [← h, ev_smul]
    congr 1; push_cast; ring
  · unfold tv0; rw [← h]

private theorem signT_lab (t : Term) : (signT t).lab = t.lab := by unfold signT; split <;> rfl

private theorem mem_insLab {x y : ℕ × ℕ} {L : List (ℕ × ℕ)} : y ∈ insLab x L ↔ y = x ∨ y ∈ L := by
  induction L with
  | nil => simp [insLab]
  | cons z L ih =>
    unfold insLab
    split_ifs
    · simp
    · rw [List.mem_cons, ih, List.mem_cons]; tauto

private theorem mem_sortLab {y : ℕ × ℕ} {L : List (ℕ × ℕ)} : y ∈ L.foldr insLab [] ↔ y ∈ L := by
  induction L with
  | nil => simp
  | cons z L ih => rw [List.foldr_cons, mem_insLab, ih, List.mem_cons]

private theorem renT_labOK {t : Term} {f : ℕ → ℕ} (h : renOK t f = true) : LabOK (renT f t).lab := by
  unfold renOK at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨?_, ?_⟩
  · have := of_decide_eq_true h.1
    unfold renT
    rw [List.map_map]
    exact this
  · intro x hx
    unfold renT at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := h.2 y hy
    rw [Bool.and_eq_true] at this
    simpa using this.1

/-- The canonical form of a term has the same value. -/
private theorem canonT_sound {ctx : List (ℕ × ℕ)} {ρ : ℕ → Ix 𝕀} (hρ : Fits R.so ctx ρ) {t : Term} (hl : LabOK t.lab) :
    R.tv ρ (canonT t) = R.tv ρ t := by
  have key : ∀ u : Term, LabOK u.lab → R.tv ρ { signT u with lab := (signT u).lab.foldr insLab [] } = R.tv ρ u := by
    intro u hu
    unfold tv
    rw [Env_congr (fun x => mem_sortLab (y := x) (L := (signT u).lab)) ρ, signT_lab]
    refine Finset.sum_congr rfl fun φ hφ => ?_
    obtain ⟨h0, h1⟩ := env_zero_one hu hφ hρ
    exact R.signT_tv0 h0 h1 u
  unfold canonT
  by_cases h : renOK t (canonMap t) = true
  · simp only [h, ↓reduceIte]
    rw [key _ (renT_labOK h)]
    exact R.renT_sound (fun x hx => by unfold canonMap; simp [hx]) h
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact key _ hl

end Realization

private theorem findSwap_eq : ∀ {A pre post : List Op} {o1 o2 : Op}, findSwap A = some (pre, o1, o2, post) →
    A = pre ++ o1 :: o2 :: post
  | [], _, _, _, _, h => by simp [findSwap] at h
  | [_], _, _, _, _, h => by simp [findSwap] at h
  | a :: b :: A, pre, post, o1, o2, h => by
    unfold findSwap at h
    split at h
    · rename_i p x y q e
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rw [findSwap_eq e]; rfl
    · split_ifs at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl

private theorem findTie_eq {q : List Op} : ∀ {A pre post : List Op} {o1 o2 : Op},
    findTie q A = some (pre, o1, o2, post) → A = pre ++ o1 :: o2 :: post
  | [], _, _, _, _, h => by simp [findTie] at h
  | [_], _, _, _, _, h => by simp [findTie] at h
  | a :: b :: A, pre, post, o1, o2, h => by
    unfold findTie at h
    split_ifs at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
    · split at h
      · rename_i p x y r e
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rw [findTie_eq e]; rfl
      · simp at h

private theorem findBest_eq {lab : List (ℕ × ℕ)} {ops pre post : List Op} {o1 o2 : Op}
    (h : findBest lab ops = some (pre, o1, o2, post)) : ops = pre ++ o1 :: o2 :: post := by
  unfold findBest at h
  split at h
  · simp at h
  · exact findTie_eq h

namespace Realization

/-- The exchange of two neighbouring operators does not change the value of a term. -/
private theorem swapT_tv {ctx : List (ℕ × ℕ)} {ρ : ℕ → Ix 𝕀} (hρ : Fits R.so ctx ρ) {t : Term} (hl : LabOK t.lab)
    {pre post : List Op} {o1 o2 : Op} (ht : t.ops = pre ++ o1 :: o2 :: post)
    (h : (okOp S (t.lab ++ ctx) o1 && okOp S (t.lab ++ ctx) o2) = true) :
    R.tv ρ t = R.tvs ρ (swapT S t pre o1 o2 post) := by
  rw [Bool.and_eq_true] at h
  have hlab : ∀ u ∈ swapT S t pre o1 o2 post, u.lab = t.lab := by
    intro u hu
    unfold swapT at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rfl
    · rw [List.mem_flatMap] at hu
      obtain ⟨⟨c, r, m⟩, -, hu⟩ := hu
      dsimp only at hu
      split at hu
      · split_ifs at hu
        · rw [List.mem_singleton] at hu; rw [hu]
        · simp at hu
      · rw [List.mem_singleton] at hu; rw [hu]
  unfold tv
  rw [Finset.sum_congr rfl fun φ hφ => by
    obtain ⟨h0, h1⟩ := env_zero_one hl hφ hρ
    exact R.swapT_sound h0 h1 ht (R.good_of_okOp hl hφ hρ h.1) (R.good_of_okOp hl hφ hρ h.2)]
  unfold tvs
  generalize swapT S t pre o1 o2 post = L at hlab
  induction L with
  | nil => simp
  | cons u L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib, ih fun v hv => hlab v (List.mem_cons_of_mem _ hv)]
    congr 1
    unfold tv
    rw [hlab u List.mem_cons_self]

/-- The result of a step has the same value as the term. -/
private def resOK (ρ : ℕ → Ix 𝕀) (t : Term) : Res → Prop
  | .more l => R.tv ρ t = R.tvs ρ l
  | .nf u => R.tv ρ t = R.tv ρ u
  | .fail => True

private theorem step2_sound {ctx : List (ℕ × ℕ)} {ρ : ℕ → Ix 𝕀} (hρ : Fits R.so ctx ρ) {u : Term} (hu : LabOK u.lab) :
    R.resOK ρ u (step2 S ctx u) := by
  unfold step2
  split
  · rename_i x s hf
    split_ifs with hq
    · have h1 := List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      change R.tv ρ u = R.tvs ρ [_]
      rw [tvs_cons, tvs_nil, add_zero]
      exact R.loop_sound hρ hu h2 (by simpa using h1) hq
    · trivial
  · split
    · rename_i o hg
      split_ifs with h0
      · change R.tv ρ u = 0
        unfold tv
        exact Finset.sum_eq_zero fun φ _ => R.getLast_sound hg h0
      · split
        · rename_i pre o1 o2 post hs
          split_ifs with h1
          · exact R.swapT_tv hρ hu (findSwap_eq hs) h1
          · trivial
        · split
          · rename_i pre o1 o2 post ht
            split_ifs with h1
            · exact R.swapT_tv hρ hu (findBest_eq ht) h1
            · trivial
          · exact (R.canonT_sound hρ hu).symm
    · exact (R.canonT_sound hρ hu).symm

/-- **One step** does not change the value. -/
private theorem step_sound {ctx : List (ℕ × ℕ)} {ρ : ℕ → Ix 𝕀} (hρ : Fits R.so ctx ρ) (t : Term) :
    R.resOK ρ t (step S ctx t) := by
  unfold step
  by_cases hc : t.cf = []
  · rw [ite_eq_left hc]
    change R.tv ρ t = 0
    unfold tv tv0
    simp [hc]
  rw [ite_eq_right hc]
  by_cases hl0 : labOK t = false
  · rw [ite_eq_left hl0]; trivial
  rw [ite_eq_right hl0]
  have hl : LabOK t.lab := labOK_iff.mp (by simpa using hl0)
  rcases hd : findDelta t t.dl with _ | ⟨dl, a, b⟩
  · -- no delta can be eliminated
    dsimp only
    split_ifs with h
    · exact R.step2_sound hρ hl
    · have h2 := R.step2_sound hρ (u := freeSub t) (by rw [freeSub_lab]; exact hl)
      have h3 := R.freeSub_sound ρ t
      cases hr : step2 S ctx (freeSub t) with
      | more l => rw [hr] at h2; exact h3.symm.trans h2
      | nf u => rw [hr] at h2; exact h3.symm.trans h2
      | fail => trivial
  · -- a delta is eliminated
    dsimp only
    have hd' := fun φ : ℕ → Ix 𝕀 => findDelta_dlt (K := K) φ hd
    split_ifs with hab
    · change R.tv ρ t = R.tvs ρ [_]
      rw [tvs_cons, tvs_nil, add_zero]
      unfold tv
      refine Finset.sum_congr rfl fun φ _ => ?_
      unfold tv0
      rw [(hd' φ).1, hab, ite_eq_left rfl, one_mul]
    · split
      · rename_i s s' ha hb
        split_ifs with hs
        · subst hs
          change R.tv ρ t = R.tvs ρ [_]
          rw [tvs_cons, tvs_nil, add_zero]
          exact R.elimT_sound hρ hl (fun φ => (hd' φ).1) hab ha hb
        · exact R.elimT_zero hρ (fun φ => (hd' φ).1) ha hb hs
      · trivial

private theorem listEq_eq {α : Type*} {f : α → α → Bool} (hf : ∀ a b, f a b = true → a = b) :
    ∀ {L M : List α}, listEq f L M = true → L = M
  | [], [], _ => rfl
  | a :: L, b :: M, h => by
    unfold listEq at h
    split at h
    · rename_i h1
      rw [hf a b h1, listEq_eq hf h]
    · simp at h
  | [], _ :: _, h => by simp [listEq] at h
  | _ :: _, [], h => by simp [listEq] at h

private theorem intEq_eq : ∀ {m n : ℤ}, intEq m n = true → m = n
  | .ofNat _, .ofNat _, h => congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  | .negSucc _, .negSucc _, h => congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)
  | .ofNat _, .negSucc _, h => Bool.noConfusion h
  | .negSucc _, .ofNat _, h => Bool.noConfusion h

private theorem opEq_eq (o p : Op) (h : opEq o p = true) : o = p := by
  obtain ⟨t, m, l, r⟩ := o
  obtain ⟨t', m', l', r'⟩ := p
  simp only [opEq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [Nat.eq_of_beq_eq_true h1, intEq_eq h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4]

private theorem pairEq_eq (x y : ℕ × ℕ) (h : pairEq x y = true) : x = y := by
  simp only [pairEq, Bool.and_eq_true] at h
  exact Prod.ext (Nat.eq_of_beq_eq_true h.1) (Nat.eq_of_beq_eq_true h.2)

/-- If the test `sameT` is positive, the terms are equal up to their coefficients. -/
theorem sameT_eq {t u : Term} (h : sameT t u = true) :
    t.ops = u.ops ∧ t.sg = u.sg ∧ t.dl = u.dl ∧ t.lab = u.lab := by
  simp only [sameT, Bool.and_eq_true] at h
  exact ⟨listEq_eq opEq_eq h.1.1.1, listEq_eq pairEq_eq h.1.1.2, listEq_eq pairEq_eq h.1.2, listEq_eq pairEq_eq h.2⟩

/-- `addT` adds the value of a term. -/
theorem addT_sound (ρ : ℕ → Ix 𝕀) (t : Term) (L : List Term) : R.tvs ρ (addT t L) = R.tv ρ t + R.tvs ρ L := by
  induction L with
  | nil => simp [addT]
  | cons u L ih =>
    unfold addT
    split_ifs with h
    · obtain ⟨h1, h2, h3, h4⟩ := sameT_eq h
      have e : R.tv ρ t + R.tv ρ u = R.tv ρ { u with cf := Poly.add t.cf u.cf } := by
        unfold tv
        rw [h4, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun φ _ => ?_
        unfold tv0
        rw [h1, h2, h3, ev_add, ← add_smul]
        congr 1; ring
      rw [tvs_cons, ← add_assoc, e]
      dsimp only
      split_ifs with hc
      · have : R.tv ρ { u with cf := Poly.add t.cf u.cf } = 0 := by unfold tv tv0; simp [hc]
        rw [this, zero_add]
      · rw [tvs_cons]
    · rw [tvs_cons, ih, tvs_cons]; abel

/-- **The normal form is correct**: the value of a sum of terms does not change. -/
theorem norm_sound {ctx : List (ℕ × ℕ)} {ρ : ℕ → Ix 𝕀} (hρ : Fits R.so ctx ρ) : ∀ (n : ℕ) (todo done : List Term),
    R.tvs ρ (norm S ctx n todo done).1 + R.tvs ρ (norm S ctx n todo done).2 = R.tvs ρ todo + R.tvs ρ done
  | 0, todo, done => by unfold norm; exact add_comm _ _
  | _ + 1, [], done => by unfold norm; exact add_comm _ _
  | n + 1, t :: ts, done => by
    have h := R.step_sound hρ t
    unfold norm
    rcases hs : step S ctx t with l | u | _
    · rw [hs] at h
      dsimp only
      rw [norm_sound hρ n, tvs_append, tvs_cons, h]
    · rw [hs] at h
      dsimp only
      rw [norm_sound hρ n, addT_sound, tvs_cons, h]; abel
    · dsimp only
      exact add_comm _ _

end Realization

end VertexAlgebraTools.IndexCalculus
