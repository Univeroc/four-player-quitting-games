; benchmark generated from python API
(set-info :status unknown)
(declare-fun y () Real)
(declare-fun B () Real)
(declare-fun z () Real)
(assert
 (let ((?x99 (* 4.0 y)))
 (>= ?x99 1.0)))
(assert
 (<= (* 8.0 y) 5.0))
(assert
 (>= (* 4.0 B) 11.0))
(assert
 (let ((?x177 (* 3.0 z)))
 (= ?x177 (* y (+ 1.0 (* 4.0 y))))))
(assert
 (< (* (* (* 8.0 B) y) (- 1.0 z)) (* z (+ 1.0 (* 2.0 y)))))
(check-sat)
