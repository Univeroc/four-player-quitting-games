; benchmark generated from python API
(set-info :status unknown)
(declare-fun y () Real)
(declare-fun x () Real)
(declare-fun z () Real)
(assert
 (let ((?x24 (* 8.0 y)))
 (>= ?x24 3.0)))
(assert
 (let ((?x24 (* 8.0 y)))
 (<= ?x24 5.0)))
(assert
 (let ((?x83 (* 182.0 y)))
 (let ((?x33 (* 100.0 x)))
 (>= ?x33 ?x83))))
(assert
 (let ((?x185 (* 221.0 y)))
 (let ((?x33 (* 100.0 x)))
 (<= ?x33 ?x185))))
(assert
 (let ((?x184 (* 5.0 z)))
 (>= ?x184 (* 2.0 y))))
(assert
 (<= (* 100.0 z) 81.0))
(assert
 (let ((?x144 (* 20.0 z)))
 (<= ?x144 (- (* 38.0 y) 7.0))))
(assert
 (let (($x50 (and (= (* 8.0 y) 5.0) (>= (* 1000.0 z) 694.0) (<= (- (* 98.0 z) (* 9.0 x)) (* 180.0 (- 1.0 z))))))
(let (($x109 (and (= (* 8.0 y) 3.0) (<= (* 1000.0 z) 335.0) (>= (+ (* 102.0 z) (* 2.0 x)) (* 55.0 (- 1.0 z))))))
(or (<= (* (* 293.0 x) (- 1.0 z)) (* 22.0 (+ 1.0 x))) (>= (* 300.0 x) (* 175.0 (+ 1.0 x))) (>= (* 27.0 z) 22.0) (>= (* 9.0 x) (* 75.0 z)) $x109 $x50))))
(check-sat)
