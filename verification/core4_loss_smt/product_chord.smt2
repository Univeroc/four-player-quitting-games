; benchmark generated from python API
(set-info :status unknown)
(declare-fun u () Real)
(declare-fun v () Real)
(declare-fun h () Real)
(declare-fun r4 () Real)
(declare-fun z () Real)
(assert
 (>= u 0.0))
(assert
 (>= v 0.0))
(assert
 (>= h 0.0))
(assert
 (>= r4 0.0))
(assert
 (>= z 0.0))
(assert
 (<= z 1.0))
(assert
 (let ((?x64 (* (* (* (+ 1.0 u) (+ 1.0 v)) (+ 1.0 h)) (+ 1.0 r4))))
(let ((?x72 (* (* (+ 1.0 (* u z)) (+ 1.0 (* v z))) (+ 1.0 (* h z)))))
(> (* ?x72 (+ 1.0 (* r4 z))) (+ 1.0 (* (- ?x64 1.0) z))))))
(check-sat)
