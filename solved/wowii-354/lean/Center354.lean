import Full354

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem graph354_diam_pair_dist : graph354.dist 33 0 = 11 := by
  let p : graph354.Walk 33 0 := (SimpleGraph.Walk.cons (show graph354.Adj 33 31 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 31 28 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 28 24 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 24 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 34 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 3 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 3 2 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 2 1 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 1 0 by decide) (SimpleGraph.Walk.nil))))))))))))
  have hp : p.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    simp [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
  obtain ⟨q,hq,hql⟩ := graph354_connected.exists_path_of_dist 33 0
  have hpq : p = q := congrArg Subtype.val (graph354_isTree.isAcyclic.subsingleton_path _ _ |>.elim ⟨p,hp⟩ ⟨q,hq⟩)
  have hlen : p.length = 11 := by decide
  rw [← hpq] at hql
  omega

theorem graph354_center19_eccent_le : graph354.eccent 19 ≤ 6 := by
  rw [graph354.eccent_le_iff]
  intro v
  fin_cases v
  · exact (graph354.edist_le (show graph354.Walk 19 0 from (SimpleGraph.Walk.cons (show graph354.Adj 19 34 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 3 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 3 2 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 2 1 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 1 0 by decide) (SimpleGraph.Walk.nil))))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 1 from (SimpleGraph.Walk.cons (show graph354.Adj 19 34 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 3 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 3 2 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 2 1 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 2 from (SimpleGraph.Walk.cons (show graph354.Adj 19 34 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 3 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 3 2 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 3 from (SimpleGraph.Walk.cons (show graph354.Adj 19 34 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 3 by decide) (SimpleGraph.Walk.nil)))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 4 from (SimpleGraph.Walk.cons (show graph354.Adj 19 34 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.nil))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 5 from (SimpleGraph.Walk.cons (show graph354.Adj 19 34 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 5 by decide) (SimpleGraph.Walk.nil)))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 6 from (SimpleGraph.Walk.cons (show graph354.Adj 19 34 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 5 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 5 6 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 7 from (SimpleGraph.Walk.cons (show graph354.Adj 19 34 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 5 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 5 6 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 6 7 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 8 from (SimpleGraph.Walk.cons (show graph354.Adj 19 34 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 5 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 5 6 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 6 7 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 7 8 by decide) (SimpleGraph.Walk.nil))))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 9 from (SimpleGraph.Walk.cons (show graph354.Adj 19 34 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 3 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 3 2 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 2 9 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 10 from (SimpleGraph.Walk.cons (show graph354.Adj 19 34 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 5 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 5 6 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 6 10 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 11 from (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 20 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 20 17 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 17 13 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 13 11 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 12 from (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 21 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 21 18 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 18 14 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 14 12 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 13 from (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 20 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 20 17 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 17 13 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 14 from (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 21 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 21 18 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 18 14 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 15 from (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 20 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 20 17 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 17 15 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 16 from (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 21 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 21 18 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 18 16 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 17 from (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 20 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 20 17 by decide) (SimpleGraph.Walk.nil)))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 18 from (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 21 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 21 18 by decide) (SimpleGraph.Walk.nil)))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 19 from (SimpleGraph.Walk.nil))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 20 from (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 20 by decide) (SimpleGraph.Walk.nil))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 21 from (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 21 by decide) (SimpleGraph.Walk.nil))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 22 from (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.nil)))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 23 from (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.nil)))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 24 from (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 24 by decide) (SimpleGraph.Walk.nil))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 25 from (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 25 by decide) (SimpleGraph.Walk.nil))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 26 from (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 25 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 25 29 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 29 26 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 27 from (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 24 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 24 28 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 28 27 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 28 from (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 24 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 24 28 by decide) (SimpleGraph.Walk.nil)))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 29 from (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 25 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 25 29 by decide) (SimpleGraph.Walk.nil)))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 30 from (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 25 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 25 29 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 29 30 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 31 from (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 24 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 24 28 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 28 31 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 32 from (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 25 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 25 29 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 29 30 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 30 32 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 33 from (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 24 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 24 28 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 28 31 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 31 33 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 34 from (SimpleGraph.Walk.cons (show graph354.Adj 19 34 by decide) (SimpleGraph.Walk.nil)))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 19 35 from (SimpleGraph.Walk.cons (show graph354.Adj 19 34 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 34 35 by decide) (SimpleGraph.Walk.nil))))).trans (by decide)

theorem graph354_center34_eccent_le : graph354.eccent 34 ≤ 6 := by
  rw [graph354.eccent_le_iff]
  intro v
  fin_cases v
  · exact (graph354.edist_le (show graph354.Walk 34 0 from (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 3 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 3 2 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 2 1 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 1 0 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 1 from (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 3 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 3 2 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 2 1 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 2 from (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 3 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 3 2 by decide) (SimpleGraph.Walk.nil)))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 3 from (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 3 by decide) (SimpleGraph.Walk.nil))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 4 from (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.nil)))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 5 from (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 5 by decide) (SimpleGraph.Walk.nil))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 6 from (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 5 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 5 6 by decide) (SimpleGraph.Walk.nil)))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 7 from (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 5 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 5 6 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 6 7 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 8 from (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 5 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 5 6 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 6 7 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 7 8 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 9 from (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 3 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 3 2 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 2 9 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 10 from (SimpleGraph.Walk.cons (show graph354.Adj 34 4 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 4 5 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 5 6 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 6 10 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 11 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 20 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 20 17 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 17 13 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 13 11 by decide) (SimpleGraph.Walk.nil))))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 12 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 21 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 21 18 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 18 14 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 14 12 by decide) (SimpleGraph.Walk.nil))))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 13 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 20 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 20 17 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 17 13 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 14 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 21 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 21 18 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 18 14 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 15 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 20 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 20 17 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 17 15 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 16 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 21 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 21 18 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 18 16 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 17 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 20 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 20 17 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 18 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 21 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 21 18 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 19 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.nil)))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 20 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 20 by decide) (SimpleGraph.Walk.nil)))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 21 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 21 by decide) (SimpleGraph.Walk.nil)))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 22 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.nil))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 23 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.nil))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 24 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 24 by decide) (SimpleGraph.Walk.nil)))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 25 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 25 by decide) (SimpleGraph.Walk.nil)))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 26 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 25 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 25 29 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 29 26 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 27 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 24 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 24 28 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 28 27 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 28 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 24 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 24 28 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 29 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 25 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 25 29 by decide) (SimpleGraph.Walk.nil))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 30 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 25 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 25 29 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 29 30 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 31 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 24 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 24 28 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 28 31 by decide) (SimpleGraph.Walk.nil)))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 32 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 23 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 23 25 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 25 29 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 29 30 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 30 32 by decide) (SimpleGraph.Walk.nil))))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 33 from (SimpleGraph.Walk.cons (show graph354.Adj 34 19 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 19 22 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 22 24 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 24 28 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 28 31 by decide) (SimpleGraph.Walk.cons (show graph354.Adj 31 33 by decide) (SimpleGraph.Walk.nil))))))))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 34 from (SimpleGraph.Walk.nil))).trans (by decide)
  · exact (graph354.edist_le (show graph354.Walk 34 35 from (SimpleGraph.Walk.cons (show graph354.Adj 34 35 by decide) (SimpleGraph.Walk.nil)))).trans (by decide)

#print axioms graph354_diam_pair_dist
#print axioms graph354_center19_eccent_le
#print axioms graph354_center34_eccent_le

theorem graph354_radius_eq_six : graph354.radius = 6 := by
  have hupper : graph354.radius ≤ 6 :=
    (graph354.radius_le_eccent (u := (19 : V354))).trans graph354_center19_eccent_le
  have hpair : graph354.edist 33 0 = 11 := by
    rw [← (graph354_connected 33 0).coe_dist_eq_edist]
    exact_mod_cast graph354_diam_pair_dist
  have hdiam : (11 : ℕ∞) ≤ graph354.ediam := hpair ▸ graph354.edist_le_ediam
  have hlow : (6 : ℕ∞) ≤ graph354.radius := by
    by_contra h
    have hlt : graph354.radius < 6 := lt_of_not_ge h
    have hr5 : graph354.radius ≤ (↑(5 : ℕ) : ℕ∞) := by
      have h56 : (↑(5 : ℕ) : ℕ∞) + 1 = 6 := by decide
      exact ENat.lt_natCast_add_one_iff.mp (by simpa only [h56] using hlt)
    have hd10 : graph354.ediam ≤ 10 := by
      calc
        graph354.ediam ≤ 2 * graph354.radius := graph354.ediam_le_two_mul_radius
        _ ≤ 2 * (5 : ℕ∞) := by
          simpa [two_mul] using add_le_add hr5 hr5
        _ = 10 := by decide
    have : (11 : ℕ∞) ≤ 10 := hdiam.trans hd10
    exact (by decide : ¬((11 : ℕ∞) ≤ 10)) this
  exact le_antisymm hupper hlow

theorem graph354_centers_19_34 :
    (19 : V354) ∈ graph354.center ∧ (34 : V354) ∈ graph354.center := by
  constructor
  · change graph354.eccent 19 = graph354.radius
    rw [graph354_radius_eq_six]
    exact le_antisymm graph354_center19_eccent_le
      (graph354_radius_eq_six ▸ graph354.radius_le_eccent)
  · change graph354.eccent 34 = graph354.radius
    rw [graph354_radius_eq_six]
    exact le_antisymm graph354_center34_eccent_le
      (graph354_radius_eq_six ▸ graph354.radius_le_eccent)

#print axioms graph354_centers_19_34
