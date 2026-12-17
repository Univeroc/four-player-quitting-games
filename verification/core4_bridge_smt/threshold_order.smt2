; benchmark generated from python API
(set-info :status unknown)
(declare-fun a () Real)
(assert
 (>= a 0.0))
(assert
 (<= a 1.0))
(assert
 (<= (* 5.0 a) 1.0))
(assert
 (> (* (+ 1.0 (* 3.0 a)) (+ 5.0 (* 3.0 a))) (* (- 1.0 a) (+ 9.0 (* 11.0 a)))))
(check-sat)
