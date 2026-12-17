; benchmark generated from python API
(set-info :status unknown)
(declare-fun B () Real)
(declare-fun I () Real)
(assert
 (>= (* 4.0 B) 11.0))
(assert
 (<= B 3.0))
(assert
 (>= I 0.0))
(assert
 (<= I 1.0))
(assert
 (or (>= (* 61.0 B) 294.0) (<= (* (* 5.0 (- (* 2890.0 B) 7461.0)) 117.0) (* 78975.0 I))))
(check-sat)
