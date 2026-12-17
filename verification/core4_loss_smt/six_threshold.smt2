; benchmark generated from python API
(set-info :status unknown)
(declare-fun t () Real)
(assert
 (= (+ (- (* (* 6.0 t) t) (* 22.0 t)) 9.0) 0.0))
(assert
 (>= t 0.0))
(assert
 (<= t 1.0))
(assert
 (or (>= (* 40.0 t) 19.0) (<= (* 2.0 t) 0.0)))
(check-sat)
