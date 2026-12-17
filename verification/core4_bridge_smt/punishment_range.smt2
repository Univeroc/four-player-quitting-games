; benchmark generated from python API
(set-info :status unknown)
(declare-fun a () Real)
(declare-fun z () Real)
(assert
 (let ((?x79 (* 3.0 a)))
 (>= ?x79 2.0)))
(assert
 (<= a 1.0))
(assert
 (let ((?x93 (* 100.0 z)))
 (>= ?x93 37.0)))
(assert
 (let ((?x93 (* 100.0 z)))
 (<= ?x93 38.0)))
(assert
 (let ((?x253 (- (* (* 8.0 (+ 1.0 a)) z) (* (+ 1.0 (* 3.0 a)) (- 1.0 z)))))
(or (<= (- 1.0 (* (+ 1.0 a) z)) 0.0) (<= ?x253 0.0))))
(check-sat)
