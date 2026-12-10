import OMAStatements.S_mo_512085
import Mathlib

/-!
# Rational threshold tests for Euclidean dispersion on a polygon boundary

This reduction separates computing the scalar cut from recovering a witness at a
supplied feasible threshold. It proves the geometric facts needed for the two
steps to imply exact optimization for every rational input polygon with interior:

* Rational points on the boundary are dense there. A supporting functional
  selects a face containing all vertices of positive weight in a representation
  of the point. Rational combinations in the face stay on the boundary.
* A strict improvement preserves all finitely many squared-distance inequalities
  after simultaneous approximation by rational boundary points.
* Compactness makes the set of attainable thresholds closed, so a scalar
  determined by rational strict tests is itself attainable.

The target convention is squared Euclidean distance. The two computational
hypotheses use the original input, time model, and algebraic-number encoding.
Source: https://mathoverflow.net/questions/512085
Credit: @ZedingZhang
-/

namespace OMA.R_mo_512085_R1

open Set OMA.S_mo_512085
open scoped BigOperators

/-- Real convexity after closing a set stable under rational segment parameters. -/
lemma closure_convex_of_rat_segments (S : Set Point)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℚ, 0 ≤ t → t ≤ 1 →
       (1 - (t : ℝ)) • x + (t : ℝ) • y ∈ S) : Convex ℝ (closure S) := by
  intro x hx y hy a b ha hb hab
  have hseg (u v : Point) (hu : u ∈ S) (hv : v ∈ S) :
      a • u + b • v ∈ closure S := by
    let g (t : ℝ) := (1-t) • u + t • v
    have hm : MapsTo g (Icc 0 1 ∩ range ((↑) : ℚ → ℝ)) S := by
      rintro _ ⟨ht, q, rfl⟩
      apply h u hu v hv q
      · exact_mod_cast ht.1
      · exact_mod_cast ht.2
    have hnt : (Icc (0 : ℝ) 1).Nontrivial :=
      ⟨0, by norm_num, 1, by norm_num, by norm_num⟩
    have hb' : b ∈ closure (Icc 0 1 ∩ range ((↑) : ℚ → ℝ)) := by
      rw [closure_ordConnected_inter_rat (s := Icc (0 : ℝ) 1) (by infer_instance) hnt]
      exact subset_closure ⟨hb, by linarith⟩
    have hlim := hm.closure (by dsimp [g]; fun_prop) hb'
    simpa only [g, show 1 - b = a by linarith] using hlim
  let f (p : Point × Point) := a • p.1 + b • p.2
  have hm : MapsTo f (S ×ˢ S) (closure S) := fun p hp => hseg p.1 p.2 hp.1 hp.2
  have hxy : (x,y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
  simpa only [closure_closure, f] using hm.closure (by dsimp [f]; fun_prop) hxy

lemma region_compact (I : Input) : IsCompact (region I) := by
  let V : Set Point := (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) '' {q | q ∈ I.vertices}
  have hV : V.Finite := I.vertices.finite_toSet.image _
  have he : region I = convexHull ℝ V := by
    unfold region
    congr 1
    ext p
    simp only [V, mem_image, mem_ofPred_eq]
    exact exists_congr fun q => and_congr_right fun _ => eq_comm
  rw [he]
  exact hV.isCompact_convexHull ℝ

/-- Every boundary point of the rational hull is a limit of rational boundary points.
    A supporting face contains the positive-weight vertices of a convex representation.
    Rational combinations of points in that face remain rational and on the boundary. -/
lemma boundary_rat_dense (I : Input) (hint : (interior (region I)).Nonempty)
    {p : Point} (hp : p ∈ frontier (region I)) :
    p ∈ closure {x : Point | x ∈ frontier (region I) ∧
        ∃ q : ℚ × ℚ, x = ((q.1 : ℝ), (q.2 : ℝ))} := by
  classical
  let A := region I
  let liftQ (q : ℚ × ℚ) : Point := ((q.1 : ℝ), (q.2 : ℝ))
  let V := (I.vertices.map liftQ).toFinset
  have hV : (V : Set Point) = {x | ∃ q ∈ I.vertices, x = liftQ q} := by
    ext x
    simp only [V, Finset.mem_coe, List.mem_toFinset, List.mem_map, mem_ofPred_eq]
    exact exists_congr fun q => and_congr_right fun _ => eq_comm
  have he : A = convexHull ℝ (V : Set Point) := by rw [hV]; rfl
  have hconv : Convex ℝ A := he ▸ convex_convexHull _ _
  have hpA : p ∈ A := (region_compact I).isClosed.frontier_subset hp
  obtain ⟨f, hf, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point hconv hp.2 hint
  let S : Set Point := {x | x ∈ A ∧ f x = f p ∧ ∃ q, x = liftQ q}
  have hS : Convex ℝ (closure S) := by
    apply closure_convex_of_rat_segments
    rintro x ⟨hx, hfx, q, rfl⟩ y ⟨hy, hfy, r, rfl⟩ t ht ht'
    have ht0 : 0 ≤ (t : ℝ) := by exact_mod_cast ht
    have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht'
    refine ⟨hconv hx hy (sub_nonneg.mpr ht1) ht0 (by ring), ?_, ?_⟩
    · simp only [map_add, map_smul, smul_eq_mul, hfx, hfy]
      ring
    · refine ⟨((1-t)*q.1+t*r.1, (1-t)*q.2+t*r.2), ?_⟩
      ext <;> simp [liftQ, smul_eq_mul]
  have hnot : f '' interior A ⊆ Iio (f p) := by
    rw [← interior_Iic]
    exact interior_maximal (image_subset_iff.2 (fun x hx => hmax x (interior_subset hx)))
      (f.isOpenMap_of_ne_zero hf _ isOpen_interior)
  have hbound : S ⊆ {x : Point | x ∈ frontier (region I) ∧ ∃ q, x = liftQ q} := by
    rintro x ⟨hx, heq, hr⟩
    refine ⟨⟨subset_closure hx, ?_⟩, hr⟩
    intro hi
    have hh := hnot ⟨x, hi, rfl⟩
    exact (ne_of_lt hh) heq
  apply closure_mono hbound
  obtain ⟨w, hw, hsum, hpoint⟩ := Finset.mem_convexHull'.mp (he ▸ hpA)
  have hvers {v : Point} (hv : v ∈ V) : v ∈ A := by
    rw [he]
    exact subset_convexHull _ _ hv
  have htotal : ∑ v ∈ V, w v * (f p - f v) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
    have hfpoint := congrArg f hpoint
    simp only [map_sum, map_smul, smul_eq_mul] at hfpoint
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun v hv => mul_nonneg (hw v hv) (sub_nonneg.mpr (hmax v (hvers hv))))).mp htotal
  let F := V.filter fun v => w v ≠ 0
  have hsub : F ⊆ V := Finset.filter_subset _ _
  have hrem {v : Point} (hv : v ∈ V) (hn : v ∉ F) : w v = 0 := by
    simpa [F, hv] using hn
  have hsum' : ∑ v ∈ F, w v = 1 := (Finset.sum_subset hsub (fun _ hv hn => hrem hv hn)).trans hsum
  have hpoint' : ∑ v ∈ F, w v • v = p := by
    refine (Finset.sum_subset hsub (fun v hv hn => ?_)).trans hpoint
    simp [hrem hv hn]
  rw [← hpoint']
  apply hS.sum_mem (fun v hv => hw v (hsub hv)) hsum'
  intro v hv
  obtain ⟨hvV, hwv⟩ := Finset.mem_filter.mp hv
  have hfv := (sub_eq_zero.mp ((mul_eq_zero.mp (hzero v hvV)).resolve_left hwv)).symm
  obtain ⟨q, _, hq⟩ := hV ▸ (show v ∈ (V : Set Point) from hvV)
  exact subset_closure ⟨hvers hvV, hfv, q, hq⟩

/-- The set of attainable squared thresholds is closed. The compact factor
    consists of all labelled boundary configurations. -/
lemma feasible_values_closed (I : Input) (hc : IsCompact (region I)) :
    IsClosed {r : ℝ | ∃ P, Feasible I P r} := by
  classical
  let B := frontier (region I)
  have hB : IsCompact B := hc.of_isClosed_subset isClosed_frontier hc.isClosed.frontier_subset
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let X := (Fin I.pointCount → B)
  let K := {ij : Fin I.pointCount × Fin I.pointCount // ij.1 ≠ ij.2}
  let S : Set (X × ℝ) := ⋂ k : K, {z | z.2 ≤
    squaredDistance ((z.1 k.1.1 : B) : Point) ((z.1 k.1.2 : B) : Point)}
  have hS : IsClosed S := by
    apply isClosed_iInter
    intro k
    apply isClosed_le continuous_snd
    dsimp [squaredDistance, X]
    fun_prop
  have he : {r : ℝ | ∃ P, Feasible I P r} = Prod.snd '' S := by
    ext r
    constructor
    · rintro ⟨P, hP, hd⟩
      refine ⟨(fun i => ⟨P i, hP i⟩, r), ?_, rfl⟩
      exact mem_iInter.mpr fun k => hd _ _ k.2
    · rintro ⟨⟨P, r⟩, hP, rfl⟩
      exact ⟨fun i => (P i : Point), fun i => (P i).2,
        fun i j hij => mem_iInter.mp hP (⟨(i,j), hij⟩ : K)⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace S hS

/-- Strict improvement is witnessed by rational boundary points, even when
    the maximizing coordinates are irrational. Only finitely many strict
    pairwise inequalities have to survive the simultaneous approximation. -/
lemma rational_strict_witness (I : Input)
    (hdense : ∀ p ∈ frontier (region I), p ∈ closure {x : Point |
      x ∈ frontier (region I) ∧ ∃ q : ℚ × ℚ, x = ((q.1 : ℝ), (q.2 : ℝ))})
    {P : Fin I.pointCount → Point} {s : ℝ} (hP : Feasible I P s)
    {q : ℚ} (hq : (q : ℝ) < s) :
    ∃ Q : Fin I.pointCount → ℚ × ℚ,
      (∀ i, (((Q i).1 : ℝ), ((Q i).2 : ℝ)) ∈ frontier (region I)) ∧
      ∀ i j, i ≠ j → q < ((Q i).1 - (Q j).1)^2 + ((Q i).2 - (Q j).2)^2 := by
  classical
  let S := {x : Point | x ∈ frontier (region I) ∧ ∃ q : ℚ × ℚ, x = ((q.1 : ℝ),(q.2 : ℝ))}
  let K := {ij : Fin I.pointCount × Fin I.pointCount // ij.1 ≠ ij.2}
  let U : Set (Fin I.pointCount → Point) := ⋂ k : K, {z |
    (q : ℝ) < squaredDistance (z k.1.1) (z k.1.2)}
  have hopen : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro k
    apply isOpen_lt continuous_const
    dsimp [squaredDistance]
    fun_prop
  have hu : P ∈ U := mem_iInter.mpr fun k => hq.trans_le (hP.2 _ _ k.2)
  have hc : P ∈ closure (univ.pi fun _ : Fin I.pointCount => S) :=
    mem_closure_pi.mpr fun i _ => hdense _ (hP.1 i)
  obtain ⟨Y, hY, hS⟩ := mem_closure_iff.mp hc U hopen hu
  have hrat (i) : ∃ a : ℚ × ℚ, Y i = ((a.1 : ℝ), (a.2 : ℝ)) := (hS i (mem_univ _)).2
  choose Q hQ using hrat
  refine ⟨Q, fun i => hQ i ▸ (hS i (mem_univ _)).1, ?_⟩
  intro i j hij
  have hlt := mem_iInter.mp hY (⟨(i,j), hij⟩ : K)
  change (q : ℝ) < squaredDistance (Y i) (Y j) at hlt
  rw [hQ i, hQ j] at hlt
  dsimp [squaredDistance] at hlt
  exact_mod_cast hlt

/-- Compute the scalar algebraic number specified by the strict rational packing
    cut. Each test uses rational boundary coordinates and rational distances. -/
def H1 : Prop :=
  ∃ value : Input → RootDescription,
    Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodeRoot value) ∧
    ∀ I : Input, 2 ≤ I.pointCount → (interior (region I)).Nonempty →
      ∃ r : ℝ, Represents (value I) r ∧ ∀ q : ℚ, (q : ℝ) < r ↔
        ∃ Q : Fin I.pointCount → ℚ × ℚ,
          (∀ i, (((Q i).1 : ℝ), ((Q i).2 : ℝ)) ∈ frontier (region I)) ∧
          ∀ i j, i ≠ j → q < ((Q i).1 - (Q j).1)^2 + ((Q i).2 - (Q j).2)^2

/-- Feasible-threshold search: for any polynomial-time algebraic threshold
    supplied from the input, recover a placement when the threshold is attainable.
    A uniform solver taking the threshold as a second argument suffices. -/
def H2 : Prop :=
  ∀ value : Input → RootDescription,
    Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodeRoot value) →
    ∃ place : Input → PlacementCode,
      Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodePlacement place) ∧
      ∀ I : Input, 2 ≤ I.pointCount → (interior (region I)).Nonempty →
        ∀ r : ℝ, Represents (value I) r → (∃ P, Feasible I P r) →
          ∃ P : Fin I.pointCount → Point,
            (place I).length = I.pointCount ∧
            (∀ i : Fin I.pointCount, ∃ c : RootDescription × RootDescription,
              (place I)[i.val]? = some c ∧ Represents c.1 (P i).1 ∧ Represents c.2 (P i).2) ∧
            Feasible I P r

theorem main : H1 → H2 → type_of% @OMA.S_mo_512085.main := by
  intro hv hs
  obtain ⟨value, hpoly, hvalue⟩ := hv
  obtain ⟨place, hpoly', hplace⟩ := hs value hpoly
  refine ⟨place, hpoly', ?_⟩
  intro I hn hint
  obtain ⟨r, hrepr, hcut⟩ := hvalue I hn hint
  have below : Iio r ⊆ {s : ℝ | ∃ P, Feasible I P s} := by
    intro s hsr
    obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn (show s < r from hsr)
    obtain ⟨Q, hQ, hd⟩ := (hcut q).mp hqr
    refine ⟨fun i => (((Q i).1 : ℝ), ((Q i).2 : ℝ)), hQ, ?_⟩
    intro i j hij
    apply hsq.le.trans
    dsimp [squaredDistance]
    exact_mod_cast (hd i j hij).le
  have hatt : ∃ P, Feasible I P r := by
    apply closure_minimal below (feasible_values_closed I (region_compact I))
    rw [closure_Iio]
    exact (le_refl r : r ≤ r)
  obtain ⟨P, hlen, hcodes, hfeas⟩ := hplace I hn hint r hrepr hatt
  refine ⟨P, r, hlen, hcodes, hfeas, ?_⟩
  intro Q s hQ
  by_contra! hlt
  obtain ⟨q, hrq, hqs⟩ := exists_rat_btwn hlt
  have h := rational_strict_witness I (fun _ hp => boundary_rat_dense I hint hp) hQ hqs
  exact (not_lt_of_ge hrq.le) ((hcut q).mpr h)

end OMA.R_mo_512085_R1
