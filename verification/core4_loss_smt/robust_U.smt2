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
 (let ((?x161 (+ (- (- (- 22.0 (* 102.0 z)) (* 2.0 x)) (* 202.0 y)) (* (* 400.0 x) y))))
(let ((?x54 (+ (- (+ (- 175.0 (* 98.0 z)) (* 302.0 x)) (* 98.0 y)) (* (* 20.0 x) y))))
(let (($x167 (<= (- (+ (- 22.0 (* 102.0 z)) (* 298.0 x)) (* 102.0 y)) (* 55.0 (* (+ 1.0 x) (+ 1.0 y))))))
(or $x167 (>= ?x54 (* 180.0 (* (+ 1.0 x) (+ 1.0 y)))) (<= ?x161 0.0))))))
(check-sat)
