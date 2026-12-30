module

public import VertexAlgebraTools.IndexCalculus.Products

/-!
# The calculus for operator products: multiples, derivatives and sums over an index

`Realization.tvs_scaleT`, `Realization.T_tvs` and `Realization.tvs_bindT` show that the functions `scaleT`, `dT` and
`bindT` compute multiples, derivatives and sums over an index.
-/

@[expose] public section

namespace VertexAlgebraTools.IndexCalculus

open VertexSuperAlgebra

variable {K M 𝕀 : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup M] [Module K M] [VertexSuperAlgebra K M]
  [Fintype 𝕀] [DecidableEq 𝕀] {S : Sig} (R : Realization S K M 𝕀)

namespace Realization

/-- The value of a multiple. -/
theorem tvs_scaleT (ρ : ℕ → Ix 𝕀) (c : Poly) (L : List Term) : R.tvs ρ (scaleT c L) = ev R.val c • R.tvs ρ L := by
  induction L with
  | nil => simp [scaleT]
  | cons t L ih =>
    have e : scaleT c (t :: L) = { t with cf := Poly.mul c t.cf } :: scaleT c L := rfl
    rw [e, tvs_cons, tvs_cons, ih, smul_add]
    congr 1
    unfold tv
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold tv0
    rw [ev_mul, smul_smul]; congr 1; ring

private theorem T_wv (φ : ℕ → Ix 𝕀) (A : List Op) :
    T (𝕜 := K) (R.wv φ A (vac (𝕜 := K))) = ((dOps A).map fun x => (x.1 : K) • R.wv φ x.2 (vac (𝕜 := K))).sum := by
  induction A with
  | nil => simpa [dOps] using T_vac
  | cons o A ih =>
    rw [wv_cons]
    unfold dOps opv
    rw [T_prod, prod_T_left, ih, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    · push_cast; rfl
    · generalize dOps A = l
      induction l with
      | nil => simp
      | cons x l ihl =>
        rw [List.map_cons, List.sum_cons, map_add, ihl, List.map_cons, List.sum_cons]
        congr 1
        rw [map_smul]; rfl

/-- **Translation**: `dT` computes the derivative. -/
theorem T_tvs (ρ : ℕ → Ix 𝕀) (L : List Term) : T (𝕜 := K) (R.tvs ρ L) = R.tvs ρ (dT L) := by
  induction L with
  | nil => simp [dT]
  | cons t L ih =>
    have e : dT (t :: L) = ((dOps t.ops).map fun x => { t with cf := Poly.smul x.1 t.cf, ops := x.2 }) ++ dT L := rfl
    rw [tvs_cons, map_add, ih, e, tvs_append]
    congr 1
    have h1 : ∀ φ, T (𝕜 := K) (R.tv0 φ t) = (((dOps t.ops).map fun x => { t with cf := Poly.smul x.1 t.cf, ops :=
        x.2 }).map (R.tv0 φ)).sum := by
      intro φ
      unfold tv0
      rw [map_smul, T_wv, List.map_map]
      generalize dOps t.ops = l
      induction l with
      | nil => simp
      | cons x l ihl =>
        rw [List.map_cons, List.sum_cons, smul_add, ihl, List.map_cons, List.sum_cons]
        congr 1
        simp only [Function.comp, ev_smul, smul_smul]
        congr 1; ring
    unfold tv
    rw [map_sum, Finset.sum_congr rfl fun φ _ => h1 φ]
    unfold tvs
    generalize dOps t.ops = l
    induction l with
    | nil => simp
    | cons x l ihl =>
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib, ihl]; rfl

/-- A term without bound labels. -/
theorem tv_nil (ρ : ℕ → Ix 𝕀) {t : Term} (h : t.lab = []) : R.tv ρ t = R.tv0 ρ t := by
  unfold tv
  have : Env R.so t.lab ρ = {ρ} := by
    ext φ
    rw [mem_Env, h, Finset.mem_singleton]
    constructor
    · intro h2; funext l; exact h2.2 l (by simp)
    · rintro rfl; simp
  rw [this, Finset.sum_singleton]

/-- **The sum over an index** of the sort `s`, with a sign. -/
theorem tvs_bindT (ρ : ℕ → Ix 𝕀) {x s : ℕ} {sg : List (ℕ × ℕ)} {L : List Term} (h : bindOK x sg L = true) :
    R.tvs ρ (bindT x s sg L) = ∑ i with R.so i = s, signValue R.pa K (Function.update ρ x (.idx i)) sg •
        R.tvs (Function.update ρ x (.idx i)) L := by
  unfold bindOK at h
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  induction L with
  | nil => simp [bindT]
  | cons t L ih =>
    have e : bindT x s sg (t :: L) = { t with sg := sg ++ t.sg, lab := (x, s) :: t.lab } :: bindT x s sg L := rfl
    rw [e, tvs_cons, ih fun t ht => h t (List.mem_cons_of_mem _ ht)]
    simp only [tvs_cons, smul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    obtain ⟨hx, hsg⟩ := h t List.mem_cons_self
    have hx' : ∀ y ∈ t.lab, y.1 ≠ x := fun y hy e => by rw [isBound_iff.mpr ⟨y, hy, e⟩] at hx; exact absurd hx (by simp)
    -- the double sum
    unfold tv
    simp only [Finset.smul_sum]
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_nbij (fun p => p.2) ?_ ?_ ?_ ?_
    · rintro ⟨i, φ⟩ hp
      rw [Finset.mem_sigma, Finset.mem_filter, mem_Env] at hp
      obtain ⟨⟨-, hi⟩, h1, h2⟩ := hp
      dsimp only at hi h1 h2 ⊢
      rw [mem_Env]
      refine ⟨fun y hy => ?_, fun l hl => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨i, by rw [h2 x hx']; simp, hi⟩
        · exact h1 y hy
      · have hne : l ≠ x := fun e => hl (x, s) List.mem_cons_self e.symm
        rw [h2 l fun y hy => hl y (List.mem_cons_of_mem _ hy), Function.update_of_ne hne]
    · rintro ⟨i, φ⟩ hp ⟨j, ψ⟩ hq e
      rw [Finset.mem_coe, Finset.mem_sigma, mem_Env] at hp hq
      dsimp only at hp hq e
      subst e
      have h1 := hp.2.2 x hx'
      have h2 := hq.2.2 x hx'
      rw [Function.update_self] at h1 h2
      rw [h1] at h2
      injection h2 with h2
      subst h2; rfl
    · intro φ hφ
      rw [Finset.mem_coe, mem_Env] at hφ
      obtain ⟨i, h1, h2⟩ := hφ.1 (x, s) List.mem_cons_self
      refine ⟨⟨i, φ⟩, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, mem_Env]
      refine ⟨⟨Finset.mem_univ _, h2⟩, fun y hy => hφ.1 y (List.mem_cons_of_mem _ hy), fun l hl => ?_⟩
      dsimp only at h1 ⊢
      by_cases e : l = x
      · subst e; rw [h1]; simp
      · rw [Function.update_of_ne e]
        refine hφ.2 l fun y hy => ?_
        rcases List.mem_cons.mp hy with rfl | hy
        · exact fun e2 => e e2.symm
        · exact hl y hy
    · rintro ⟨i, φ⟩ hp
      rw [Finset.mem_sigma, mem_Env] at hp
      dsimp only at hp ⊢
      have h3 : signValue R.pa K φ sg = signValue R.pa K (Function.update ρ x (.idx i)) sg := by
        refine sgn_congr fun y hy => ?_
        have h4 := hsg y hy
        have h5 : ∀ l, isBound t l = false → ∀ z ∈ t.lab, z.1 ≠ l := fun l hl z hz e => by
          rw [isBound_iff.mpr ⟨z, hz, e⟩] at hl; exact absurd hl (by simp)
        exact ⟨hp.2.2 _ (h5 _ h4.1), hp.2.2 _ (h5 _ h4.2)⟩
      unfold tv0
      rw [sgn_append, h3, smul_smul]
      congr 1; ring

/-- The value of a term is a sum over the values of its first bound label. -/
theorem tv_cons (ρ : ℕ → Ix 𝕀) (cf : Poly) (sg dl : List (ℕ × ℕ)) (x s : ℕ) (lab : List (ℕ × ℕ)) (ops : List Op)
    (h : lab.all fun y => y.1 ≠ x) : R.tv ρ ⟨cf, sg, dl, (x, s) :: lab, ops⟩ =
      ∑ i with R.so i = s, R.tv (Function.update ρ x (.idx i)) ⟨cf, sg, dl, lab, ops⟩ := by
  have e := R.tvs_bindT ρ (x := x) (s := s) (sg := []) (L := [⟨cf, sg, dl, lab, ops⟩]) (by
    simp only [bindOK, List.all_cons, List.all_nil, Bool.and_true, isBound, Bool.not_eq_true', List.any_eq_false]
    intro y hy
    simpa using List.all_eq_true.mp h y hy)
  simpa [bindT] using e

end Realization

end VertexAlgebraTools.IndexCalculus
