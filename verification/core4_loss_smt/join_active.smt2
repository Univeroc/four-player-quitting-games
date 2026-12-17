; benchmark generated from python API
(set-info :status unknown)
(declare-fun y () Real)
(declare-fun B () Real)
(declare-fun z () Real)
(assert
 (let ((?x82 (* 4.0 y)))
 (>= ?x82 1.0)))
(assert
 (<= (* 8.0 y) 5.0))
(assert
 (>= (* 4.0 B) 11.0))
(assert
 (<= B 3.0))
(assert
 (let ((?x99 (* 3.0 z)))
 (= ?x99 (* y (+ 1.0 (* 4.0 y))))))
(assert
 (< (* z 3.0) (* (* 8.0 (- 3.0 B)) y)))
(check-sat)
