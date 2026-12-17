; benchmark generated from python API
(set-info :status unknown)
(declare-fun a () Real)
(declare-fun d () Real)
(assert
 (>= a 0.0))
(assert
 (<= a 1.0))
(assert
 (= (* (* 4.0 d) (+ 1.0 a)) (* (- 2.0 a) (+ 1.0 (* 3.0 a)))))
(assert
 (or (< (* 2.0 d) 1.0) (> (* 3.0 d) 2.0) (<= (* 5.0 (+ a d)) (+ 2.0 (* 3.0 a))) (<= (- (+ 81.0 (* 94.0 a)) (* (* 63.0 a) a)) 0.0)))
(check-sat)
