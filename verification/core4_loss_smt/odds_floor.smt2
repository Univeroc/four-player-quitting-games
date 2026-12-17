; benchmark generated from python API
(set-info :status unknown)
(declare-fun u () Real)
(declare-fun v () Real)
(declare-fun h () Real)
(declare-fun z () Real)
(assert
 (>= u 0.0))
(assert
 (>= v 0.0))
(assert
 (>= h 0.0))
(assert
 (>= z 0.0))
(assert
 (= (+ (+ u v) (* (* (* h z) u) v)) 1.0))
(assert
 (< (* (+ u v) (+ 1.0 (* h z))) 1.0))
(check-sat)
