use context static-pyret
import image as I
import lists as L

sqr = num-expt(_, 2)

_dimension = ~500
_width = _dimension
_height = _dimension
_centrex = _width / 2
_centrey = _height / 2
_numberofbirds = 50
_positionspread = ~1 * _dimension
_speedspread = ~5
_maxspeed = ~10.0
_border = _dimension / 50
_leaderborder = _border
_borderspeedchange = 0.2
_mindist = ~10
_matchspeedwindow = ~40
_leaderbirdrandomspeedchange = ~1
_leadermaxspeed = ~5
_barriers = [list: [list: 100, 100], [list: 220, 220]]
_barrierradius = 26

fun uniform(start, span):
  random((span * 2) + 1) + (start - span)
end

fun birdinit(_):
  [list:
    uniform(_centrex, _positionspread),
    uniform(_centrey, _positionspread),
    uniform(0, _speedspread),
    uniform(0, _speedspread)]
end

init-birds = L.range(0, _numberofbirds).map(birdinit)

world0 = {
  ticks: 0,
  last-ms: time-now(),
  fps: 0,
  birdlist: init-birds,
  size: {width: _width, height: _height},
  leaderbirdx: _dimension / 3,
  leaderbirdy: _dimension / 3,
  leaderbirdvx: 0,
  leaderbirdvy: 0
}

type BoidsWorld = {
  ticks :: Number,
  last-ms :: Number,
  fps :: Number,
  birdlist :: List<List<Number>>,
  size :: { width :: Number, height :: Number },
  leaderbirdx :: Number,
  leaderbirdy :: Number,
  leaderbirdvx :: Number,
  leaderbirdvy :: Number
}

fun ticker(w :: BoidsWorld) -> BoidsWorld block:
  var leaderbirdx = w.leaderbirdx
  var leaderbirdy = w.leaderbirdy
  var leaderbirdvx = w.leaderbirdvx
  var leaderbirdvy = w.leaderbirdvy

  when leaderbirdx < _leaderborder: leaderbirdvx := leaderbirdvx + _borderspeedchange end
  when leaderbirdy < _leaderborder: leaderbirdvy := leaderbirdvy + _borderspeedchange end
  when leaderbirdx > (_width - _leaderborder): leaderbirdvx := leaderbirdvx - _borderspeedchange end
  when leaderbirdy > (_height - _leaderborder): leaderbirdvy := leaderbirdvy - _borderspeedchange end

  leaderbirdvx := leaderbirdvx + uniform(0, _leaderbirdrandomspeedchange)
  leaderbirdvy := leaderbirdvy + uniform(0, _leaderbirdrandomspeedchange)
  speed = (num-expt(leaderbirdvx, 2) + num-expt(leaderbirdvy, 2)) ^ num-sqrt(_)
  when speed > _leadermaxspeed block:
    leaderbirdvx := leaderbirdvx * (_leadermaxspeed / speed)
    leaderbirdvy := leaderbirdvy * (_leadermaxspeed / speed)
  end
  leaderbirdx := leaderbirdx + leaderbirdvx
  leaderbirdy := leaderbirdy + leaderbirdvy

  all-birds = w.birdlist
  var i = 0
  fun update(b :: List<Number>) -> List<Number> block:
    var x = b.first
    var y = b.rest.first
    var vx = b.rest.rest.first
    var vy = b.rest.rest.rest.first
    when x < _border: vx := vx + _borderspeedchange end
    when y < _border: vy := vy + _borderspeedchange end
    when x > (_width - _border): vx := vx - _borderspeedchange end
    when y > (_height - _border): vy := vy - _borderspeedchange end
    vx := vx + (0.007 * (leaderbirdx - x))
    vy := vy + (0.007 * (leaderbirdy - y))

    var j = 0
    var avxtotal = 0
    var avytotal = 0
    var avcount = 0
    fun do_avg(b2 :: List<Number>) block:
      when j <> i block:
        dx = b2.first - x
        dy = b2.rest.first - y
        dist = (sqr(dx) + sqr(dy)) ^ num-sqrt(_)
        when dist < _mindist block:
          vx := vx - (dx * 0.2)
          vy := vy - (dy * 0.2)
        end
        when dist < _matchspeedwindow block:
          avxtotal := avxtotal + b2.rest.rest.first
          avytotal := avytotal + b2.rest.rest.rest.first
          avcount := avcount + 1
        end
      end
      j := j + 1
    end
    L.each(do_avg, all-birds)
    when 0 <> avcount block:
      vx := (0.9 * vx) + (0.1 * (avxtotal / avcount))
      vy := (0.9 * vy) + (0.1 * (avytotal / avcount))
    end
    fun bounce(barrier):
      dx = barrier.first - x
      dy = barrier.rest.first - y
      dist = (sqr(dx) + sqr(dy)) ^ num-sqrt(_)
      when dist < (_barrierradius + 15) block:
        vx := (vx - (dx * 0.1)) * 0.6
        vy := (vy - (dy * 0.1)) * 0.6
      end
    end
    L.each(bounce, _barriers)
    new-speed = (sqr(vx) + sqr(vy)) ^ num-sqrt(_)
    when new-speed > _maxspeed block:
      vx := vx * (_maxspeed / new-speed)
      vy := vy * (_maxspeed / new-speed)
    end
    i := i + 1
    [list: x + vx, y + vy, vx, vy]
  end

  next-ticks = w.ticks + 1
  now-ms = time-now()
  next-fps = if num-modulo(next-ticks, 8) == 0:
    num-round(8000 / num-max(1, now-ms - w.last-ms))
  else: w.fps end
  next-last = if num-modulo(next-ticks, 8) == 0: now-ms else: w.last-ms end
  {
    ticks: next-ticks,
    last-ms: next-last,
    fps: next-fps,
    birdlist: w.birdlist.map(update),
    size: w.size,
    leaderbirdx: leaderbirdx,
    leaderbirdy: leaderbirdy,
    leaderbirdvx: leaderbirdvx,
    leaderbirdvy: leaderbirdvy
  }
end

background = I.rectangle(_width, _height, "solid", "black")
with-barriers =
  for L.fold(img from background, barrier from _barriers):
    I.place-image(I.circle(_barrierradius, "solid", "blue"), barrier.first, barrier.rest.first, img)
  end

fun drawer(w :: BoidsWorld):
  with-boids =
    for L.fold(img from with-barriers, boid from w.birdlist):
      I.place-image(I.circle(5, "solid", "yellow"), boid.first, boid.rest.first, img)
    end
  I.place-image(I.circle(5, "solid", "white"), w.leaderbirdx, w.leaderbirdy, with-boids)
end

fun run-frames(n, w, acc):
  if n == 0: acc
  else:
    w2 = ticker(w)
    img = drawer(w2)
    s1 = I.color-at-position(img, 10, 10)
    s2 = I.color-at-position(img, 300, 250)
    run-frames(n - 1, w2, acc + 1)
  end
end

t0 = time-now()
final-acc = run-frames(250, world0, 0)
loop-ms = time-now() - t0
print("LOOP-MS " + num-to-string(loop-ms) + "\n")

check 'boids-frames':
  final-acc is 250
end