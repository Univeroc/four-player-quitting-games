; benchmark generated from python API
(set-info :status unknown)
(declare-fun u () Real)
(declare-fun v () Real)
(declare-fun r () Real)
(declare-fun s () Real)
(assert
 (> u 0.0))
(assert
 (> v 0.0))
(assert
 (let ((?x68 (* u r)))
 (< v ?x68)))
(assert
 (let ((?x72 (* v s)))
 (< u ?x72)))
(assert
 (let (($x69 (<= s 0.0)))
(let (($x66 (<= r 0.0)))
(or $x66 $x69 (<= (* r s) 1.0)))))
(check-sat)
