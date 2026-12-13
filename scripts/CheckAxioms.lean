import RandomizedMetricKMeansStatement

/-! Run with `lake env lean scripts/CheckAxioms.lean` after `lake build`.
Each line should list exactly `propext`, `Classical.choice` and `Quot.sound`. -/

#check @KMeansHistory.randomized_metric_kmeans
#print KMeansHistory.RandomizedMetricKMeansTarget
#print axioms KMeansHistory.randomized_metric_kmeans
#print axioms KMeansHistory.randomized_metric_kmeans_explicit
#print axioms KMeansHistory.randomized_metric_kmeans_legacy
