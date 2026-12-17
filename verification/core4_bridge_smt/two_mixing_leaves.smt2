; benchmark generated from python API
(set-info :status unknown)
(declare-fun a () Real)
(declare-fun u () Real)
(declare-fun v () Real)
(assert
 (let ((?x111 (* 3.0 a)))
 (>= ?x111 2.0)))
(assert
 (<= a 1.0))
(assert
 (>= u 0.0))
(assert
 (<= (* 3.0 u) 1.0))
(assert
 (>= v 0.0))
(assert
 (<= (* 3.0 v) 1.0))
(assert
 (let ((?x110 (+ (* u (- 1.0 v)) (* v (- 1.0 u)))))
(let ((?x187 (+ (* (- 2.0) (* (- 1.0 u) (- 1.0 v))) (* (- (* 3.0 a) 2.0) ?x110))))
(let ((?x93 (- (* (+ 1.0 a) (* (- 1.0 u) (- 1.0 v))) (/ (* a ?x110) 4.0))))
(or (<= (- ?x93 (* (* (* 2.0 (+ 1.0 a)) u) v)) 0.0) (>= ?x187 0.0))))))
(check-sat)
