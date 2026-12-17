; benchmark generated from python API
(set-info :status unknown)
(declare-fun y () Real)
(declare-fun x () Real)
(assert
 (let ((?x24 (* 8.0 y)))
 (>= ?x24 3.0)))
(assert
 (let ((?x24 (* 8.0 y)))
 (<= ?x24 5.0)))
(assert
 (let ((?x64 (* 32.0 y)))
 (>= (* 17.0 x) ?x64)))
(assert
 (let ((?x64 (* 32.0 y)))
 (<= (* 15.0 x) ?x64)))
(assert
 (let ((?x152 (- (+ (/ (* 4.0 y) 3.0) (* 2.0 y)) (* (* 4.0 x) y))))
(let ((?x79 (+ (- (+ 60.0 (* 105.0 x)) (* 35.0 y)) (* (* 7.0 x) y))))
(let (($x167 (<= (* 2.0 (- (- (* 3.0 x) y) (/ (* 4.0 y) 3.0))) (* (+ 1.0 x) (+ 1.0 y)))))
(or $x167 (>= ?x79 (* (* 70.0 (+ 1.0 x)) (+ 1.0 y))) (<= (- 6.0 (* 25.0 ?x152)) 0.0))))))
(check-sat)
