; benchmark generated from python API
(set-info :status unknown)
(declare-fun u () Real)
(declare-fun v () Real)
(assert
 (>= u 0.0))
(assert
 (<= u 1.0))
(assert
 (>= v 0.0))
(assert
 (<= v 1.0))
(assert
 (>= (* (* 5.0 u) v) 1.0))
(assert
 (> (* (* 5.0 (- 1.0 u)) (- 1.0 v)) (* 2.0 (- 1.0 (* u v)))))
(check-sat)
