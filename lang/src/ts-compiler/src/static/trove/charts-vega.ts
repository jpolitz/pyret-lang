import { Awaitable, definePyretModule, PNumber, PRawArray, PString, PTuple, RuntimeFFI, t } from '../ffi';

type ChartBitmapTuple = PTuple<[PNumber, PNumber, PRawArray<PNumber>]>;

let cachedVegaLib: any = null;

function getVegaLib(rt: RuntimeFFI): any {
  const optVega = rt && rt.host && rt.host.runtimeOptions ? (rt.host.runtimeOptions as any).vegaLib : null;
  if (optVega && typeof optVega.parse === 'function' && typeof optVega.View === 'function') {
    return optVega;
  }
  const gVega =
    typeof globalThis !== 'undefined' && (globalThis as any).vega
      ? (globalThis as any).vega
      : typeof (globalThis as any).window !== 'undefined' && (globalThis as any).window.vega
        ? (globalThis as any).window.vega
        : null;
  if (gVega && typeof gVega.parse === 'function' && typeof gVega.View === 'function') {
    return gVega;
  }
  if (cachedVegaLib) {
    return cachedVegaLib;
  }
  if (typeof process !== 'undefined' && process.versions && process.versions.node && typeof require === 'function') {
    const nodeFs = require('fs');
    const nodePath = require('path');
    const candidates: string[] = [];
    try {
      const pkgPath = require.resolve('vega/package.json');
      candidates.push(nodePath.join(nodePath.dirname(pkgPath), 'build', 'vega.min.js'));
    } catch (_e) {}
    if (typeof __dirname === 'string') {
      candidates.push(nodePath.resolve(__dirname, '..', '..', '..', '..', 'node_modules', 'vega', 'build', 'vega.min.js'));
      candidates.push(nodePath.resolve(__dirname, '..', '..', '..', '..', '..', 'lang', 'node_modules', 'vega', 'build', 'vega.min.js'));
    }
    if (typeof process.cwd === 'function') {
      candidates.push(nodePath.resolve(process.cwd(), 'node_modules', 'vega', 'build', 'vega.min.js'));
    }
    for (let i = 0; i < candidates.length; i++) {
      if (nodeFs.existsSync(candidates[i])) {
        const src = nodeFs.readFileSync(candidates[i], 'utf8');
        const vegaExports: any = {};
        new Function('exports', 'module', src)(vegaExports, {});
        if (typeof vegaExports.parse === 'function') {
          cachedVegaLib = vegaExports;
          return vegaExports;
        }
      }
    }
  }
  return rt.hostError('Vega chart library is not available in this environment');
}

const ChartImageTuple = t.tuple([t.num, t.num, t.rawArray(t.num)]);

const chartsVegaModule = definePyretModule({
  provides: {
    values: {
      'chart-spec': t.fn([t.any], t.str),
      'chart-image': t.fn([t.any], ChartImageTuple),
      'chart-display': t.fn([t.any], ChartImageTuple),
    },
  },
  setup(rt: RuntimeFFI) {
    function numToFloat(v: any): number {
      return rt.toFloat(v as PNumber);
    }

    function extractColorRgba(colorAdt: any): [number, number, number, number] {
      if (!rt.isAdt(colorAdt) || colorAdt.fields.length < 4) {
        return [0, 0, 0, 255];
      }
      const r = Math.max(0, Math.min(255, Math.round(numToFloat(colorAdt.fields[0]))));
      const g = Math.max(0, Math.min(255, Math.round(numToFloat(colorAdt.fields[1]))));
      const b = Math.max(0, Math.min(255, Math.round(numToFloat(colorAdt.fields[2]))));
      const a0 = Math.max(0, Math.min(1, numToFloat(colorAdt.fields[3])));
      return [r, g, b, Math.max(0, Math.min(255, Math.round(a0 * 255)))];
    }

  const VEGA_DEFAULT_COLORS = [
    '#3366cc', '#dc3912', '#ff9900', '#109618', '#990099',
    '#0099c6', '#dd4477', '#66aa00', '#b82e2e', '#316395',
    '#994499', '#22aa99', '#aaaa11', '#6633cc', '#e67300',
    '#8b0707', '#651067', '#329262', '#5574a6', '#3b3eac',
    '#b77322', '#16d620', '#b91383', '#f4359e', '#9c5935',
    '#a9c413', '#2a778d', '#668d1c', '#bea413', '#0c5922', '#743411',
  ];

  const VEGA_FONT_CONFIG = {
    signals: [
      { name: 'fontSizeScale', value: 14 },
      { name: 'titleText', value: '' },
    ],
    mark: { fontSize: { signal: 'fontSizeScale' } },
    text: { fontSize: { signal: 'fontSizeScale' } },
    title: { fontSize: { signal: '1.2 * fontSizeScale' } },
    axis: {
      labelFontSize: { signal: 'fontSizeScale' },
      titleFontSize: { signal: 'fontSizeScale' },
    },
    legend: { labelFontSize: { signal: 'fontSizeScale' } },
  };

  const VEGA_DIMENSIONS = {
    vertical: {
      primary: { dir: 'x', range: 'width', type: 'band', axes: 'bottom' },
      secondary: { dir: 'y', range: 'height', type: 'linear', axes: 'left' },
      images: { anchorProp: 'baseline', anchor: 'bottom' },
      pointers: { rangeIndex: 1, offsetDir: 'dx', offsetValue: 10, align: 'left', baseline: 'middle' },
      annotations: { align: 'center', baseline: 'top', offset: 5 },
    },
    horizontal: {
      primary: { dir: 'y', range: 'height', type: 'band', axes: 'left' },
      secondary: { dir: 'x', range: 'width', type: 'linear', axes: 'bottom' },
      images: { anchorProp: 'align', anchor: 'right' },
      pointers: { rangeIndex: 0, offsetDir: 'dy', offsetValue: -5, align: 'center', baseline: 'bottom' },
      annotations: { align: 'right', baseline: 'middle', offset: -5 },
    },
  };

  let vegaModalZIndex = 15000;

  function chartRecGet(rec: any, key: string): any {
    if (rt.isRecord(rec)) {
      return rec.dict[key];
    }
    if (rec && typeof rec === 'object') {
      return rec[key];
    }
    return undefined;
  }

  function chartOptUnwrap(optVal, defVal) {
    if (rt.isAdt(optVal)) {
      if (optVal.$name === 'some' && optVal.fields.length === 1) {
        return optVal.fields[0];
      }
      return defVal;
    }
    return (optVal === undefined || optVal === null) ? defVal : optVal;
  }

  function chartOptNum(optVal, defVal) {
    const v = chartOptUnwrap(optVal, undefined);
    return v === undefined ? defVal : numToFloat(v);
  }

  function colorAdtToHex(cVal) {
    const rgba = extractColorRgba(cVal);
    return (
      '#' +
      ('0' + rgba[0].toString(16)).slice(-2) +
      ('0' + rgba[1].toString(16)).slice(-2) +
      ('0' + rgba[2].toString(16)).slice(-2)
    );
  }

  function chartOptColor(optVal, defColor) {
    const v = chartOptUnwrap(optVal, undefined);
    return v === undefined ? defColor : colorAdtToHex(v);
  }

  function chartOptColorList(optVal) {
    const v = chartOptUnwrap(optVal, undefined);
    if (v === undefined) return [];
    return rt.toArray(v).map(colorAdtToHex);
  }

  function chartAxisScaleType(atVal) {
    if (rt.isAdt(atVal)) {
      if (atVal.$name === 'at-power') {
        return { type: 'pow', exponent: numToFloat(atVal.fields[0]) };
      }
      if (atVal.$name === 'at-log') {
        return { type: 'log', base: numToFloat(atVal.fields[0]) };
      }
      if (atVal.$name === 'at-symlog') {
        return { type: 'symlog', constant: numToFloat(atVal.fields[0]) };
      }
    }
    return { type: 'linear' };
  }

  function chartImageOptInfo(optImg) {
    const imgVal = chartOptUnwrap(optImg, undefined);
    if (imgVal === undefined || !rt.image.isImage(imgVal)) return null;
    const dims = rt.image.getDims(imgVal);
    const w = Math.max(1, dims.w);
    const h = Math.max(1, dims.h);
    const px = imgVal.fields && imgVal.fields.length >= 4 ? numToFloat(imgVal.fields[2]) : (w / 2);
    const py = imgVal.fields && imgVal.fields.length >= 4 ? numToFloat(imgVal.fields[3]) : (h / 2);
    const canv = rt.image.createCanvas(w, h);
    rt.image.renderOnCanvas(imgVal, canv);
    canv.ariaText = '<image>';
    return {
      canvas: canv,
      width: w,
      height: h,
      offsetX: px / w,
      offsetY: py / h,
    };
  }

  function parseChartWindowOptions(wRec) {
    const width = Math.max(1, Math.round(numToFloat(chartRecGet(wRec, 'width'))));
    const height = Math.max(1, Math.round(numToFloat(chartRecGet(wRec, 'height'))));
    return {
      title: String(chartRecGet(wRec, 'title') || ''),
      width: width,
      height: height,
      backgroundColor: chartOptColor(chartRecGet(wRec, 'backgroundColor'), 'transparent'),
      borderSize: numToFloat(chartRecGet(wRec, 'borderSize') || 0),
      borderColor: chartOptColor(chartRecGet(wRec, 'borderColor'), undefined),
      'x-axis': String(chartRecGet(wRec, 'x-axis') || ''),
      'y-axis': String(chartRecGet(wRec, 'y-axis') || ''),
      'x-axis-type': chartAxisScaleType(chartRecGet(wRec, 'x-axis-type')),
      'y-axis-type': chartAxisScaleType(chartRecGet(wRec, 'y-axis-type')),
      'x-min': chartOptNum(chartRecGet(wRec, 'x-min'), undefined),
      'x-max': chartOptNum(chartRecGet(wRec, 'x-max'), undefined),
      'y-min': chartOptNum(chartRecGet(wRec, 'y-min'), undefined),
      'y-max': chartOptNum(chartRecGet(wRec, 'y-max'), undefined),
      min: chartOptNum(chartRecGet(wRec, 'min'), undefined),
      max: chartOptNum(chartRecGet(wRec, 'max'), undefined),
      'num-bins': chartOptNum(chartRecGet(wRec, 'num-bins'), undefined),
      'num-samples': Math.max(2, Math.round(numToFloat(chartRecGet(wRec, 'num-samples') || 1000))),
      'show-grid-lines': Boolean(chartRecGet(wRec, 'show-grid-lines')),
      'show-minor-grid-lines': Boolean(chartRecGet(wRec, 'show-minor-grid-lines')),
      gridlineColor: chartOptColor(chartRecGet(wRec, 'gridlineColor'), undefined),
      gridlineMinspacing: chartOptNum(chartRecGet(wRec, 'gridlineMinspacing'), undefined),
      minorGridlineColor: chartOptColor(chartRecGet(wRec, 'minorGridlineColor'), undefined),
      minorGridlineMinspacing: numToFloat(chartRecGet(wRec, 'minorGridlineMinspacing') || 10),
      multiple: Boolean(chartRecGet(wRec, 'multiple')),
    };
  }

  function vegaPrepareAxisForOffsets(axis, signals) {
    signals.push({ name: 'xAxisLabelCycleSize', value: 0 });
    const prevTitle = axis.encode && axis.encode.title ? axis.encode.title : {};
    const prevTitleUpd = prevTitle.update || {};
    const prevLabels = axis.encode && axis.encode.labels ? axis.encode.labels : {};
    const prevLabelsUpd = prevLabels.update || {};
    axis.encode = Object.assign({}, axis.encode || {}, {
      title: Object.assign({}, prevTitle, {
        update: Object.assign({}, prevTitleUpd, {
          titleY: { signal: 'xAxisLabelCycleSize * 20 + 5' },
        }),
      }),
      labels: Object.assign({ name: 'xAxisLabels' }, prevLabels, {
        update: Object.assign({}, prevLabelsUpd, {
          dy: { signal: '(datum.tickIndex % xAxisLabelCycleSize) * 20 + 5' },
        }),
      }),
    });
  }

  function vegaChooseBarColor(colorsList, defaultColor, seriesIndex, itemIndex, numSeries) {
    const relevantIndex = numSeries === 1 ? itemIndex : seriesIndex;
    if (relevantIndex < colorsList.length) return colorsList[relevantIndex];
    if (defaultColor) return defaultColor;
    return seriesIndex;
  }

  function parseBarAxisData(dRec) {
    const ad = chartOptUnwrap(chartRecGet(dRec, 'axisdata'), undefined);
    if (ad === undefined) return undefined;
    const ticks = rt.toArray(chartRecGet(ad, 'ticks')).map(function(p) {
      return {
        value: numToFloat(chartRecGet(p, 'value')),
        label: String(chartRecGet(p, 'label') || ''),
      };
    });
    return {
      domainMax: numToFloat(chartRecGet(ad, 'axisTop')),
      domainMin: numToFloat(chartRecGet(ad, 'axisBottom')),
      domainRaw: ticks.map(function(p) { return p.value; }),
      labels: ticks.map(function(p) { return p.label; }),
    };
  }

  function parsePointersList(dRec) {
    const ps = chartOptUnwrap(chartRecGet(dRec, 'pointers'), undefined);
    if (ps === undefined) return [];
    return rt.toArray(ps).map(function(p) {
      return {
        value: numToFloat(chartRecGet(p, 'value')),
        label: String(chartRecGet(p, 'label') || ''),
      };
    });
  }

  function addVegaBarPointers(dRec, horizontal, primaryScale, data, marks) {
    const axesConfig = VEGA_DIMENSIONS[horizontal ? 'horizontal' : 'vertical'];
    data.push({
      name: 'pointers',
      values: parsePointersList(dRec),
      transform: <any[]>[{ type: 'filter', expr: 'inrange(datum.value, domain("secondary"))' }],
    });
    const pointerColor = chartOptColor(chartRecGet(dRec, 'pointer-color'), 'black');
    const r1: Record<string, any> = {};
    r1[axesConfig.secondary.dir] = { scale: 'secondary', field: 'value' };
    r1[axesConfig.secondary.dir + '2'] = { scale: 'secondary', field: 'value' };
    r1[axesConfig.primary.dir] = { signal: "range('" + primaryScale + "')[0]" };
    r1[axesConfig.primary.dir + '2'] = { signal: "range('" + primaryScale + "')[1]" };
    r1.stroke = { value: pointerColor };
    r1.strokeWidth = { value: 1 };
    r1.opacity = { value: 1 };
    const r2: Record<string, any> = {};
    r2[axesConfig.secondary.dir] = { scale: 'secondary', field: 'value' };
    r2[axesConfig.primary.dir] = { signal: "range('" + primaryScale + "')[" + axesConfig.pointers.rangeIndex + ']' };
    r2[axesConfig.pointers.offsetDir] = { value: axesConfig.pointers.offsetValue };
    r2.align = { value: axesConfig.pointers.align };
    r2.baseline = { value: axesConfig.pointers.baseline };
    r2.text = { field: 'label' };
    r2.fill = { value: pointerColor };
    marks.push(
      { type: 'rule', from: { data: 'pointers' }, encode: { enter: r1 } },
      { type: 'text', from: { data: 'pointers' }, encode: { enter: r2 } }
    );
  }

  function addVegaBarAnnotations(horizontal, tableSource, primaryField, primaryScale, data, marks) {
    const axesConfig = VEGA_DIMENSIONS[horizontal ? 'horizontal' : 'vertical'];
    data.push({
      name: 'annotations',
      source: tableSource,
      transform: <any[]>[{ type: 'filter', expr: 'isValid(datum.annotation)' }],
    });
    const textOffset = horizontal
      ? { signal: 'bandwidth("primary") * (1 + (datum.series % 2)) / 3' }
      : { scale: primaryScale, band: 0.5 };
    const enter: Record<string, any> = {};
    enter[axesConfig.secondary.dir] = {
      signal: 'max(datum.value0, datum.value1)',
      scale: 'secondary',
      offset: axesConfig.annotations.offset,
    };
    enter[axesConfig.primary.dir] = { scale: primaryScale, field: primaryField, offset: textOffset };
    enter.fill = [
      {
        test: 'contrast("white", scale("color", datum.series)) > contrast("black", scale("color", datum.series))',
        value: 'white',
      },
      { value: 'black' },
    ];
    enter.align = { value: axesConfig.annotations.align };
    enter.baseline = { value: axesConfig.annotations.baseline };
    enter.text = { field: 'annotation' };
    marks.push({ type: 'text', from: { data: 'annotations' }, encode: { enter: enter } });
  }

  function addVegaBarIntervals(dRec, horizontal, tableSource, primaryField, primaryScale, data, marks) {
    const axesConfig = VEGA_DIMENSIONS[horizontal ? 'horizontal' : 'vertical'];
    const intervalColor = chartOptColor(chartRecGet(dRec, 'default-interval-color'), 'black');
    data.push(
      {
        name: 'intervals',
        source: tableSource,
        transform: <any[]>[
          { type: 'filter', expr: 'isArray(datum.intervals)' },
          { type: 'formula', as: 'intervalExtent', expr: 'extent(datum.intervals)' },
        ],
      },
      {
        name: 'intervalTicks',
        source: 'intervals',
        transform: <any[]>[{ type: 'flatten', fields: ['intervals'], as: ['intervalTick'] }],
      }
    );
    const fromBottom = { scale: 'secondary', field: 'value0', offset: { scale: 'secondary', value: 0, mult: -1 } };
    const e1 = { interactive: false, stroke: { value: intervalColor }, strokeWidth: { value: 1 }, opacity: { value: 1 } };
    e1[axesConfig.secondary.dir] = { scale: 'secondary', field: 'intervalExtent[0]', offset: fromBottom };
    e1[axesConfig.secondary.dir + '2'] = { scale: 'secondary', field: 'intervalExtent[1]', offset: fromBottom };
    e1[axesConfig.primary.dir] = { scale: primaryScale, field: primaryField, offset: { scale: primaryScale, band: 0.5 } };
    e1[axesConfig.primary.dir + '2'] = { scale: primaryScale, field: primaryField, offset: { scale: primaryScale, band: 0.5 } };
    const e2 = { interactive: false, stroke: { value: intervalColor }, strokeWidth: { value: 1 }, opacity: { value: 1 } };
    e2[axesConfig.secondary.dir] = { scale: 'secondary', field: 'intervalTick', offset: fromBottom };
    e2[axesConfig.primary.dir] = {
      scale: primaryScale,
      field: primaryField,
      offset: {
        scale: primaryScale,
        band: 0.5,
        offset: { signal: "-0.5 * min(bandwidth('" + primaryScale + "'), 10)" },
      },
    };
    e2[axesConfig.primary.dir + '2'] = {
      scale: primaryScale,
      field: primaryField,
      offset: {
        scale: primaryScale,
        band: 0.5,
        offset: { signal: "0.5 * min(bandwidth('" + primaryScale + "'), 10)" },
      },
    };
    marks.push(
      { type: 'rule', from: { data: 'intervals' }, encode: { enter: e1 } },
      { type: 'rule', from: { data: 'intervalTicks' }, encode: { enter: e2 } }
    );
  }

  function appendBarMark(horizontal, marksSource, heightField, primaryScale, tooltip, marks) {
    const axesConfig = VEGA_DIMENSIONS[horizontal ? 'horizontal' : 'vertical'];
    const enter: Record<string, any> = {
      fill: [
        { test: 'isValid(datum.image)', value: 'transparent' },
        { test: 'isValid(datum.color)', field: 'color' },
        { scale: 'color', field: 'series' },
      ],
      tooltip: tooltip,
      strokeWidth: { value: 2 },
      stroke: [
        {
          test: 'contrast("white", scale("color", datum.series)) > contrast("black", scale("color", datum.series))',
          value: 'white',
        },
        { value: 'black' },
      ],
    };
    enter[axesConfig.primary.dir] = { scale: primaryScale, field: heightField };
    enter[axesConfig.primary.range] = { scale: primaryScale, band: 1, offset: -1 };
    enter[axesConfig.secondary.dir] = { scale: 'secondary', field: 'value0' };
    enter[axesConfig.secondary.dir + '2'] = { scale: 'secondary', field: 'value1' };
    marks.push({
      type: 'rect',
      name: 'bars',
      from: { data: marksSource },
      encode: {
        enter: enter,
        update: { strokeOpacity: { signal: 'hoveredSeries == datum.series ? 1 : 0' } },
        hover: { strokeOpacity: { value: 1 } },
      },
    });
  }

  function buildPieChartSpec(wOpts, dRec) {
    const rows = rt.toArray(chartRecGet(dRec, 'rows'));
    const colorsList = chartOptColorList(chartRecGet(dRec, 'colors'));
    const piehole = numToFloat(chartRecGet(dRec, 'piehole') || 0);
    const startingAngle = numToFloat(chartRecGet(dRec, 'startingAngle') || 0);
    const collapseThreshold = numToFloat(chartRecGet(dRec, 'collapseThreshold') || 0);
    const COLLAPSED_ID = -1;
    const scales: any[] = [
      {
        name: 'color',
        type: 'ordinal',
        domain: { data: 'largeEnough', field: 'id' },
        range: colorsList.concat(VEGA_DEFAULT_COLORS),
      },
      {
        name: 'sortedColor',
        type: 'ordinal',
        domain: { data: 'table', field: 'id' },
        range: { data: 'table', field: 'color' },
      },
      {
        name: 'legends',
        type: 'ordinal',
        domain: [COLLAPSED_ID].concat(rows.map(function(_r, idx) { return idx; })),
        range: ['Other'].concat(rows.map(function(r) { return String(chartRecGet(r, 'label') || ''); })),
      },
    ];
    const signals: any[] = [
      { name: 'centerX', update: 'width / 2' },
      { name: 'centerY', update: 'height / 2' },
      { name: 'outerRadius', update: 'min(width / 2, height / 2)' },
      { name: 'innerRadius', update: 'outerRadius * ' + String(piehole) },
      { name: 'cornerRadius', update: '0' },
      { name: 'startAngle', update: '0' },
      { name: 'endAngle', update: String(2 * Math.PI) },
      { name: 'padAngle', update: '0' },
      { name: 'rotation', update: String((startingAngle * Math.PI) / 180) },
      { name: 'collapseThreshold', update: String(collapseThreshold) },
      {
        name: 'hoveredId',
        update: 'null',
        on: [
          {
            events: [
              { markname: 'legend-labels', type: 'mouseover' },
              { markname: 'legend-symbols', type: 'mouseover' },
            ],
            force: true,
            update: 'datum.value',
          },
          {
            events: [
              { markname: 'legend-labels', type: 'mouseout' },
              { markname: 'legend-symbols', type: 'mouseout' },
            ],
            force: true,
            update: 'null',
          },
        ],
      },
    ];
    const rawValues = rows.map(function(r, idx) {
      const imgInfo = chartImageOptInfo(chartRecGet(r, 'image'));
      return {
        id: idx,
        label: String(chartRecGet(r, 'label') || ''),
        value: numToFloat(chartRecGet(r, 'value')),
        offset: numToFloat(chartRecGet(r, 'offset') || 0),
        image: imgInfo ? imgInfo.canvas : undefined,
      };
    });
    const data: any[] = [
      {
        name: 'rawTable',
        values: rawValues,
        transform: <any[]>[{ type: 'joinaggregate', ops: ['sum'], fields: ['value'], as: ['total'] }],
      },
      {
        name: 'largeEnough',
        source: 'rawTable',
        transform: <any[]>[{ type: 'filter', expr: 'datum.value >= (collapseThreshold * datum.total)' }],
      },
      {
        name: 'collapsed',
        source: 'rawTable',
        transform: <any[]>[
          { type: 'filter', expr: 'datum.value < (collapseThreshold * datum.total)' },
          { type: 'aggregate', ops: ['sum', 'min'], fields: ['value', 'total'], as: ['value', 'total'] },
          { type: 'formula', as: 'label', expr: '"Other"' },
          { type: 'formula', as: 'id', expr: '-1' },
          { type: 'formula', as: 'offset', expr: '0' },
        ],
      },
      {
        name: 'table',
        source: ['largeEnough', 'collapsed'],
        transform: <any[]>[
          {
            type: 'pie',
            field: 'value',
            startAngle: { signal: 'startAngle' },
            endAngle: { signal: 'endAngle' },
          },
          {
            type: 'formula',
            as: 'color',
            expr: "datum.id == -1 ? 'gray' : scale('color', datum.id)",
          },
          { type: 'formula', as: 'startAngle', expr: 'datum.startAngle + rotation' },
          { type: 'formula', as: 'endAngle', expr: 'datum.endAngle + rotation' },
          { type: 'formula', as: 'midAngle', expr: '(datum.startAngle + datum.endAngle) / 2' },
          { type: 'formula', as: 'offsetX', expr: 'datum.offset * sin(datum.midAngle)' },
          { type: 'formula', as: 'offsetY', expr: 'datum.offset * cos(datum.midAngle)' },
          { type: 'formula', as: 'textX', expr: '(datum.offset + 0.9 * outerRadius) * sin(datum.midAngle)' },
          { type: 'formula', as: 'textY', expr: '(datum.offset + 0.9 * outerRadius) * cos(datum.midAngle)' },
          { type: 'formula', as: 'imgX', expr: '(datum.offset * outerRadius + 0.55 * outerRadius) * sin(datum.midAngle)' },
          { type: 'formula', as: 'imgY', expr: '(datum.offset * outerRadius + 0.55 * outerRadius) * cos(datum.midAngle)' },
        ],
      },
      {
        name: 'pieImages',
        source: 'table',
        transform: <any[]>[{ type: 'filter', expr: 'isValid(datum.image)' }],
      },
    ];
    const tooltip = {
      signal: '{ title: datum.label, Value: datum.value + " (" + format(datum.value / datum.total, ".2%") + ")" }',
    };
    const marks: any[] = [
      {
        type: 'arc',
        name: 'arcs',
        from: { data: 'table' },
        encode: {
          enter: {
            fill: { field: 'color' },
            strokeWidth: { value: 2 },
            stroke: [
              { test: 'contrast("white", datum.color) > contrast("black", datum.color)', value: 'white' },
              { value: 'black' },
            ],
          },
          update: {
            id: { signal: 'datum.id' },
            x: { signal: 'centerX + (datum.offsetX * outerRadius)' },
            y: { signal: 'centerY - (datum.offsetY * outerRadius)' },
            startAngle: { field: 'startAngle' },
            endAngle: { field: 'endAngle' },
            padAngle: { signal: 'padAngle' },
            innerRadius: { signal: 'innerRadius' },
            outerRadius: { signal: 'outerRadius' },
            cornerRadius: { signal: 'cornerRadius' },
            strokeOpacity: { signal: 'hoveredId == datum.id ? 1 : 0' },
            tooltip: tooltip,
          },
          hover: { strokeOpacity: { value: 1 } },
        },
      },
      {
        type: 'image',
        from: { data: 'pieImages' },
        encode: {
          enter: {
            image: { field: 'image' },
            align: { value: 'center' },
            baseline: { value: 'middle' },
            tooltip: tooltip,
          },
          update: {
            xc: { signal: 'centerX + datum.imgX' },
            yc: { signal: 'centerY - datum.imgY' },
          },
        },
      },
      {
        type: 'text',
        from: { data: 'table' },
        encode: {
          update: {
            fill: [
              { test: 'contrast("white", datum.color) > contrast("black", datum.color)', value: 'white' },
              { value: 'black' },
            ],
            text: { signal: 'format(datum.value / datum.total, ".2%")' },
            xc: { signal: 'centerX + datum.textX' },
            yc: { signal: 'centerY - datum.textY' },
            align: { value: 'center' },
            baseline: { value: 'middle' },
          },
        },
      },
    ];
    const legends: any[] = [
      {
        type: 'symbol',
        fill: 'sortedColor',
        symbolType: 'square',
        encode: {
          labels: {
            name: 'legend-labels',
            interactive: true,
            update: { text: { scale: 'legends', field: 'value' }, cursor: { value: 'pointer' } },
          },
          symbols: {
            name: 'legend-symbols',
            interactive: true,
            update: { cursor: { value: 'pointer' } },
          },
        },
      },
    ];
    return {
      $schema: 'https://vega.github.io/schema/vega/v6.json',
      description: wOpts.title,
      title: wOpts.title ? { text: { signal: 'titleText' } } : undefined,
      width: wOpts.width,
      height: wOpts.height,
      padding: 0,
      autosize: 'fit',
      background: wOpts.backgroundColor,
      data: data,
      signals: signals,
      scales: scales,
      marks: marks,
      legends: legends,
      config: VEGA_FONT_CONFIG,
    };
  }

  function buildBarChartSpec(wOpts, dRec) {
    const horizontal = Boolean(chartRecGet(dRec, 'horizontal'));
    const axesConfig = VEGA_DIMENSIONS[horizontal ? 'horizontal' : 'vertical'];
    const axis = parseBarAxisData(dRec);
    const bandwidth = numToFloat(chartRecGet(dRec, 'bandwidth') || 0.8);
    const colorsList = chartOptColorList(chartRecGet(dRec, 'colors'));
    const defaultColor = chartOptColor(chartRecGet(dRec, 'color'), '');
    const rows = rt.toArray(chartRecGet(dRec, 'rows'));
    const dataValues = rows.map(function(r, idx) {
      const rawVal = numToFloat(chartRecGet(r, 'value'));
      const imgInfo = chartImageOptInfo(chartRecGet(r, 'image'));
      const ann = chartOptUnwrap(chartRecGet(r, 'annotation'), undefined);
      let rawInts: any[] = [];
      if (Boolean(chartRecGet(r, 'has-error-pair'))) {
        const ep = rt.toArray(chartRecGet(r, 'error-pair')).map(numToFloat);
        if (ep.length !== 2) {
          rt.raise('error-bars: on row ' + idx + ', 2 intervals must be given (received ' + ep.length + ').');
        }
        if (ep[0] > 0) {
          rt.raise('error-bars: on row ' + idx + ', first pair must be non-positive.');
        }
        if (ep[1] < 0) {
          rt.raise('error-bars: on row ' + idx + ', second pair must be non-negative.');
        }
        rawInts = [rawVal + ep[0], rawVal + ep[1]];
      } else {
        rawInts = rt.toArray(chartRecGet(r, 'intervals')).map(numToFloat);
      }
      return {
        label: String(chartRecGet(r, 'label') || ''),
        rawValue: rawVal,
        color: vegaChooseBarColor(colorsList, defaultColor, 0, idx, 1),
        image: imgInfo ? imgInfo.canvas : undefined,
        annotation: ann !== undefined ? String(ann) : undefined,
        series: 0,
        intervals: rawInts.length > 0 ? rawInts : undefined,
      };
    });
    const dataTable = {
      name: 'table',
      values: dataValues,
      transform: <any[]>[
        {
          type: 'formula',
          as: 'color',
          expr: 'isString(datum.color) ? datum.color : scale("color", datum.series)',
        },
        { type: 'formula', as: 'value', expr: 'datum.rawValue' },
        {
          type: 'stack',
          groupby: ['label'],
          sort: { field: 'series' },
          field: 'value',
          as: ['value0', 'value1'],
        },
      ],
    };
    const data: any[] = [dataTable];
    const signals: any[] = [{ name: 'hoveredSeries', update: 'null' }];
    const secAxisType = axesConfig.secondary.dir === 'x' ? wOpts['x-axis-type'] : wOpts['y-axis-type'];
    const secMin = horizontal ? (wOpts['x-min'] ?? wOpts['y-min']) : wOpts['y-min'];
    const secMax = horizontal ? (wOpts['x-max'] ?? wOpts['y-max']) : wOpts['y-max'];
    const scales: any[] = [
      {
        name: 'primary',
        type: 'band',
        range: axesConfig.primary.range,
        domain: { data: 'table', field: 'label' },
        padding: 1 - bandwidth,
      },
      Object.assign(
        {
          name: 'secondary',
          range: axesConfig.secondary.range,
          nice: true,
          zero: true,
          domain: axis ? { signal: 'extent(domain("secondaryLabels"))' } : { data: 'table', field: 'value' },
          domainMin: secMin,
          domainMax: secMax,
        },
        secAxisType
      ),
      {
        name: 'color',
        type: 'ordinal',
        domain: VEGA_DEFAULT_COLORS.map(function(_c, i) { return i; }),
        range: VEGA_DEFAULT_COLORS,
      },
    ];
    if (axis) {
      scales.push({
        name: 'secondaryLabels',
        type: 'ordinal',
        domain: axis.domainRaw,
        range: axis.labels,
      });
    }
    const axisLabels = { x: wOpts['x-axis'], y: wOpts['y-axis'] };
    const axes: any[] = [
      { orient: axesConfig.primary.axes, scale: 'primary', zindex: 1, title: axisLabels[axesConfig.primary.dir] },
      { orient: axesConfig.secondary.axes, scale: 'secondary', zindex: 1, grid: false, title: axisLabels[axesConfig.secondary.dir] },
      { orient: axesConfig.secondary.axes, scale: 'secondary', zindex: 0, grid: true, ticks: false, labels: false },
    ];
    if (axis) {
      axes[1].values = axis.domainRaw;
      axes[1].encode = {
        labels: { update: { text: { signal: 'scale("secondaryLabels", datum.value)' } } },
      };
    }
    vegaPrepareAxisForOffsets(axes[horizontal ? 1 : 0], signals);
    const tooltips: any[] = [
      {
        test: 'isArray(datum.intervals) && datum.intervals.length > 0',
        signal: '{ title: datum.label, Values: datum.value, Intervals: datum.intervals }',
      },
      { signal: '{ title: datum.label, Values: datum.value }' },
    ];
    const marks: any[] = [];
    appendBarMark(horizontal, 'table', 'label', 'primary', tooltips, marks);
    data.push({
      name: 'images',
      source: 'table',
      transform: <any[]>[{ type: 'filter', expr: 'isValid(datum.image)' }],
    });
    const imgEnter: Record<string, any> = {
      image: { field: 'image' },
      stroke: { value: '#666666' },
      strokeWidth: { value: 10 },
      strokeOpacity: { value: 1 },
      aspect: { value: false },
      tooltip: tooltips,
    };
    imgEnter[axesConfig.primary.dir] = { scale: 'primary', field: 'label' };
    imgEnter[axesConfig.secondary.dir] = { signal: 'max(scale("secondary", datum.value0), scale("secondary", datum.value1))' };
    imgEnter[axesConfig.primary.range] = { scale: 'primary', band: 1, offset: -1 };
    imgEnter[axesConfig.secondary.range] = { signal: 'abs(scale("secondary", datum.value1) - scale("secondary", datum.value0))' };
    imgEnter[axesConfig.images.anchorProp] = { value: axesConfig.images.anchor };
    marks.push({ type: 'image', from: { data: 'images' }, encode: { enter: imgEnter } });
    addVegaBarPointers(dRec, horizontal, 'primary', data, marks);
    addVegaBarAnnotations(horizontal, 'table', 'label', 'primary', data, marks);
    addVegaBarIntervals(dRec, horizontal, 'table', 'label', 'primary', data, marks);
    return {
      $schema: 'https://vega.github.io/schema/vega/v6.json',
      description: wOpts.title,
      title: wOpts.title ? { text: { signal: 'titleText' } } : undefined,
      width: wOpts.width,
      height: wOpts.height,
      padding: 0,
      autosize: 'fit',
      background: wOpts.backgroundColor,
      data: data,
      signals: signals,
      scales: scales,
      axes: axes,
      marks: marks,
      config: VEGA_FONT_CONFIG,
    };
  }

  function buildMultiBarChartSpec(wOpts, dRec) {
    const horizontal = Boolean(chartRecGet(dRec, 'horizontal'));
    const axesConfig = VEGA_DIMENSIONS[horizontal ? 'horizontal' : 'vertical'];
    const colorsList = chartOptColorList(chartRecGet(dRec, 'colors'));
    const axis = parseBarAxisData(dRec);
    const legendsList = rt.toArray(chartRecGet(dRec, 'legends')).map(String);
    const stackType = String(chartRecGet(dRec, 'is-stacked') || 'none');
    const isStacked = stackType !== 'none';
    const isNotFullStacked = stackType !== 'relative' && stackType !== 'percent';
    const bandwidth = numToFloat(chartRecGet(dRec, 'bandwidth') || 0.8);
    const rows = rt.toArray(chartRecGet(dRec, 'rows'));
    const dataValues: any[] = [];
    rows.forEach(function(r, i) {
      const lbl = String(chartRecGet(r, 'label') || '');
      const vals = rt.toArray(chartRecGet(r, 'values')).map(numToFloat);
      const hasAnns = Boolean(chartRecGet(r, 'has-annotations'));
      const anns = hasAnns ? rt.toArray(chartRecGet(r, 'annotations')) : [];
      if (hasAnns && anns.length !== vals.length) {
        rt.raise('annotations: length mismatch on row ' + i + '. Expected ' + vals.length + ', received ' + anns.length);
      }
      const hasErrs = Boolean(chartRecGet(r, 'has-error-pairs'));
      const errsList = hasErrs ? rt.toArray<any>(chartRecGet(r, 'error-pairs')) : [];
      if (hasErrs && errsList.length !== vals.length) {
        rt.raise('error-bars: length mismatch on row ' + i + '. Expected ' + vals.length + ', received ' + errsList.length);
      }
      const hasInts = Boolean(chartRecGet(r, 'has-intervals'));
      const intsList = hasInts ? rt.toArray<any>(chartRecGet(r, 'intervals')) : [];
      if (hasInts && intsList.length !== vals.length) {
        rt.raise('intervals: length mismatch on row ' + i + '. Expected ' + vals.length + ', received ' + intsList.length);
      }
      vals.forEach(function(val, sIdx) {
        const annOpt = hasAnns ? anns[sIdx] : undefined;
        const ann = chartOptUnwrap(annOpt, undefined);
        let rawInts: any[] = [];
        if (hasErrs) {
          const ep = rt.toArray(errsList[sIdx]).map(numToFloat);
          if (ep.length !== 2) {
            rt.raise('error-bars: on row ' + i + ' column ' + sIdx + ', 2 intervals must be given.');
          }
          if (ep[0] > 0) {
            rt.raise('error-bars: on row ' + i + ' column ' + sIdx + ', first pair must be non-positive.');
          }
          if (ep[1] < 0) {
            rt.raise('error-bars: on row ' + i + ' column ' + sIdx + ', second pair must be non-negative.');
          }
          rawInts = [val + ep[0], val + ep[1]];
        } else if (hasInts) {
          rawInts = rt.toArray(intsList[sIdx]).map(numToFloat);
        }
        dataValues.push({
          label: lbl,
          rawValue: val,
          color: vegaChooseBarColor(colorsList, '', sIdx, i, vals.length),
          image: undefined,
          annotation: ann !== undefined ? String(ann) : undefined,
          series: sIdx,
          intervals: rawInts.length > 0 ? rawInts : undefined,
        });
      });
    });
    const dataTable = {
      name: 'table',
      values: dataValues,
      transform: <any[]>[
        {
          type: 'formula',
          as: 'desc',
          expr: 'isString(datum.annotation) ? datum.annotation : scale("legends", datum.series)',
        },
      ],
    };
    if (isStacked) {
      if (stackType !== 'absolute') {
        dataTable.transform.push(
          { type: 'joinaggregate', groupby: ['label'], ops: ['sum'], fields: ['rawValue'], as: ['totalValue'] },
          { type: 'formula', as: 'value', expr: 'datum.rawValue / datum.totalValue' }
        );
      } else {
        dataTable.transform.push({ type: 'formula', as: 'value', expr: 'datum.rawValue' });
      }
      dataTable.transform.push({
        type: 'stack',
        groupby: ['label'],
        sort: { field: 'series' },
        field: 'value',
        as: ['value0', 'value1'],
      });
    } else {
      dataTable.transform.push(
        { type: 'formula', as: 'value', expr: 'datum.rawValue' },
        { type: 'formula', as: 'value0', expr: '0' },
        { type: 'formula', as: 'value1', expr: 'datum.value' }
      );
    }
    const data: any[] = [dataTable];
    const signals: any[] = [
      {
        name: 'hoveredSeries',
        update: 'null',
        on: [
          {
            events: [
              { markname: 'legend-labels', type: 'mouseover' },
              { markname: 'legend-symbols', type: 'mouseover' },
            ],
            force: true,
            update: 'datum.value',
          },
          {
            events: [
              { markname: 'legend-labels', type: 'mouseout' },
              { markname: 'legend-symbols', type: 'mouseout' },
            ],
            force: true,
            update: 'null',
          },
        ],
      },
    ];
    const secAxisType = axesConfig.secondary.dir === 'x' ? wOpts['x-axis-type'] : wOpts['y-axis-type'];
    const secMin = horizontal ? (wOpts['x-min'] ?? wOpts['y-min']) : wOpts['y-min'];
    const secMax = horizontal ? (wOpts['x-max'] ?? wOpts['y-max']) : wOpts['y-max'];
    const scales: any[] = [
      {
        name: 'primary',
        type: 'band',
        range: axesConfig.primary.range,
        domain: { data: 'table', field: 'label' },
        padding: 1 - bandwidth,
      },
      Object.assign(
        {
          name: 'secondary',
          range: axesConfig.secondary.range,
          nice: true,
          zero: true,
          domain: axis && isNotFullStacked
            ? { signal: 'extent(domain("secondaryLabels"))' }
            : { data: 'table', field: 'value1' },
          domainMin: secMin,
          domainMax: secMax,
        },
        secAxisType
      ),
      {
        name: 'color',
        type: 'ordinal',
        domain: { data: 'table', field: 'series' },
        range: colorsList.concat(VEGA_DEFAULT_COLORS),
      },
      {
        name: 'legends',
        type: 'ordinal',
        domain: legendsList.map(function(_l, idx) { return idx; }),
        range: legendsList,
      },
    ];
    if (axis) {
      scales.push({
        name: 'secondaryLabels',
        type: 'ordinal',
        domain: axis.domainRaw,
        range: axis.labels,
      });
    }
    const axisLabels = { x: wOpts['x-axis'], y: wOpts['y-axis'] };
    const axes: any[] = [
      { orient: axesConfig.primary.axes, scale: 'primary', zindex: 1, title: axisLabels[axesConfig.primary.dir] },
      { orient: axesConfig.secondary.axes, scale: 'secondary', zindex: 1, grid: false, ticks: isNotFullStacked, labels: isNotFullStacked },
      { orient: axesConfig.secondary.axes, scale: 'secondary', zindex: 0, grid: true, ticks: !isNotFullStacked, labels: !isNotFullStacked },
    ];
    axes[isNotFullStacked ? 1 : 2].title = axisLabels[axesConfig.secondary.dir];
    if (axis) {
      axes[1].values = axis.domainRaw;
      axes[1].encode = {
        labels: { update: { text: { signal: 'scale("secondaryLabels", datum.value)' } } },
      };
    }
    if (stackType === 'percent') {
      axes[1].format = '.2%';
      axes[2].format = '.2%';
    }
    vegaPrepareAxisForOffsets(axes[horizontal ? 1 : 0], signals);
    const marks: any[] = [];
    const groupEnter = {};
    groupEnter[axesConfig.primary.dir] = { scale: 'primary', field: 'label' };
    const groupMark = {
      type: 'group',
      from: { facet: { data: 'table', name: 'facet', groupby: 'label' } },
      data: [],
      encode: { enter: groupEnter },
      signals: [{ name: axesConfig.primary.range, update: 'bandwidth("primary")' }],
      scales: [
        {
          name: 'primaryGrouped',
          type: 'band',
          range: axesConfig.primary.range,
          domain: { data: 'facet', field: 'series' },
        },
      ],
      marks: [],
    };
    let tooltipValue = 'datum.value';
    if (!isStacked) {
      marks.push(groupMark);
    } else if (stackType === 'percent') {
      tooltipValue = "(datum.rawValue + ' (' + format(datum.value, '.2%') + ')')";
    } else if (stackType === 'relative') {
      tooltipValue = "(datum.rawValue + ' (' + format(datum.value, '.4') + ')')";
    } else {
      tooltipValue = 'datum.rawValue';
    }
    const primaryScaleName = isStacked ? 'primary' : 'primaryGrouped';
    const tooltips: any[] = [
      {
        test: 'isArray(datum.intervals) && datum.intervals.length > 0',
        signal: '{ title: datum.label, Series: datum.desc, Value: ' + tooltipValue + ', Intervals: datum.intervals }',
      },
      { signal: '{ title: datum.label, Series: datum.desc, Value: ' + tooltipValue + ' }' },
    ];
    appendBarMark(
      horizontal,
      isStacked ? 'table' : 'facet',
      isStacked ? 'label' : 'series',
      primaryScaleName,
      tooltips,
      isStacked ? marks : groupMark.marks
    );
    addVegaBarPointers(dRec, horizontal, 'primary', data, marks);
    addVegaBarAnnotations(
      horizontal,
      isStacked ? 'table' : 'facet',
      isStacked ? 'label' : 'series',
      primaryScaleName,
      isStacked ? data : groupMark.data,
      isStacked ? marks : groupMark.marks
    );
    if (isNotFullStacked) {
      addVegaBarIntervals(
        dRec,
        horizontal,
        isStacked ? 'table' : 'facet',
        isStacked ? 'label' : 'series',
        primaryScaleName,
        isStacked ? data : groupMark.data,
        isStacked ? marks : groupMark.marks
      );
    }
    const legends: any[] = [
      {
        direction: horizontal ? 'vertical' : 'horizontal',
        orient: horizontal ? 'right' : 'top',
        columns: horizontal ? 1 : 4,
        type: 'symbol',
        fill: 'color',
        symbolType: 'square',
        encode: {
          labels: {
            name: 'legend-labels',
            interactive: true,
            update: { text: { scale: 'legends', field: 'value' }, cursor: { value: 'pointer' } },
          },
          symbols: {
            name: 'legend-symbols',
            interactive: true,
            update: { cursor: { value: 'pointer' } },
          },
        },
      },
    ];
    return {
      $schema: 'https://vega.github.io/schema/vega/v6.json',
      description: wOpts.title,
      title: wOpts.title ? { text: { signal: 'titleText' } } : undefined,
      width: wOpts.width,
      height: wOpts.height,
      padding: 0,
      autosize: 'fit',
      background: wOpts.backgroundColor,
      data: data,
      signals: signals,
      scales: scales,
      axes: axes,
      marks: marks,
      legends: legends,
      config: VEGA_FONT_CONFIG,
    };
  }

  function buildBoxPlotSpec(wOpts, dRec) {
    const horizontal = Boolean(chartRecGet(dRec, 'horizontal'));
    const axesConfig = VEGA_DIMENSIONS[horizontal ? 'horizontal' : 'vertical'];
    const boxes = rt.toArray(chartRecGet(dRec, 'boxes'));
    const showOutliers = Boolean(chartRecGet(dRec, 'show-outliers'));
    const color = chartOptColor(chartRecGet(dRec, 'color'), VEGA_DEFAULT_COLORS[0]);
    const minVal = wOpts.min ?? (horizontal ? wOpts['x-min'] : wOpts['y-min']);
    const maxVal = wOpts.max ?? (horizontal ? wOpts['x-max'] : wOpts['y-max']);
    const data: any[] = [
      {
        name: 'table',
        values: boxes.map(function(b) {
          return {
            label: String(chartRecGet(b, 'label') || ''),
            maxVal: numToFloat(chartRecGet(b, 'max-val')),
            minVal: numToFloat(chartRecGet(b, 'min-val')),
            firstQuartile: numToFloat(chartRecGet(b, 'first-quartile')),
            median: numToFloat(chartRecGet(b, 'median')),
            thirdQuartile: numToFloat(chartRecGet(b, 'third-quartile')),
            highWhisker: numToFloat(chartRecGet(b, 'high-whisker')),
            lowWhisker: numToFloat(chartRecGet(b, 'low-whisker')),
            highOutliers: rt.toArray(chartRecGet(b, 'high-outliers')).map(numToFloat),
            lowOutliers: rt.toArray(chartRecGet(b, 'low-outliers')).map(numToFloat),
          };
        }),
      },
      {
        name: 'highOutliers',
        source: 'table',
        transform: <any[]>[
          { type: 'filter', expr: String(showOutliers) },
          { type: 'flatten', fields: ['highOutliers'], as: ['highOutlier'] },
        ],
      },
      {
        name: 'lowOutliers',
        source: 'table',
        transform: <any[]>[
          { type: 'filter', expr: String(showOutliers) },
          { type: 'flatten', fields: ['lowOutliers'], as: ['lowOutlier'] },
        ],
      },
    ];
    const signals: any[] = [
      { name: 'minValue', update: 'extent(pluck(data("table"), "minVal"))[0]' },
      { name: 'maxValue', update: 'extent(pluck(data("table"), "maxVal"))[1]' },
    ];
    const outlierPart = showOutliers ? ", 'bottom whisker': datum.lowWhisker, 'top whisker': datum.highWhisker" : '';
    const tooltipSig =
      "{ title: datum.label, minimum: datum.minVal, maximum: datum.maxVal, 'first quartile': datum.firstQuartile, median: datum.median, 'third quartile': datum.thirdQuartile" +
      outlierPart +
      ' }';
    const P = axesConfig.primary.dir;
    const P2 = P + '2';
    const PC = P + 'c';
    const S = axesConfig.secondary.dir;
    const S2 = S + '2';
    const SC = S + 'c';
    const clipEnter = {};
    clipEnter[P] = { signal: 'range("primary")[0]' };
    clipEnter[P2] = { signal: 'range("primary")[1]' };
    clipEnter[S] = { signal: 'range("secondary")[0]' };
    clipEnter[S2] = { signal: 'range("secondary")[1]' };
    const whiskerEnter = { fill: { value: color } };
    whiskerEnter[axesConfig.primary.range] = { value: 1 };
    const whiskerUpd = { tooltip: { signal: tooltipSig } };
    whiskerUpd[PC] = { scale: 'primary', field: 'label', offset: { scale: 'primary', band: 0.5 } };
    whiskerUpd[S] = { scale: 'secondary', field: showOutliers ? 'lowWhisker' : 'minVal' };
    whiskerUpd[S2] = { scale: 'secondary', field: showOutliers ? 'highWhisker' : 'maxVal' };
    const minTickEnter = { fill: { value: color } };
    minTickEnter[axesConfig.secondary.range] = { value: 2 };
    const minTickUpd = { tooltip: { signal: tooltipSig } };
    minTickUpd[PC] = { scale: 'primary', field: 'label', offset: { scale: 'primary', band: 0.5 } };
    minTickUpd[axesConfig.primary.range] = { scale: 'primary', band: 0.25 };
    minTickUpd[S] = { scale: 'secondary', field: showOutliers ? 'lowWhisker' : 'minVal' };
    const maxTickEnter = { fill: { value: color } };
    maxTickEnter[axesConfig.secondary.range] = { value: 2 };
    const maxTickUpd = { tooltip: { signal: tooltipSig } };
    maxTickUpd[PC] = { scale: 'primary', field: 'label', offset: { scale: 'primary', band: 0.5 } };
    maxTickUpd[axesConfig.primary.range] = { scale: 'primary', band: 0.25 };
    maxTickUpd[S] = { scale: 'secondary', field: showOutliers ? 'highWhisker' : 'maxVal' };
    const iqrUpd = { tooltip: { signal: tooltipSig } };
    iqrUpd[PC] = { scale: 'primary', field: 'label', offset: { scale: 'primary', band: 0.5 } };
    iqrUpd[axesConfig.primary.range] = { scale: 'primary', band: 0.5 };
    iqrUpd[S] = { scale: 'secondary', field: 'firstQuartile' };
    iqrUpd[S2] = { scale: 'secondary', field: 'thirdQuartile' };
    const medEnter = { fill: { value: color } };
    medEnter[axesConfig.secondary.range] = { value: 2 };
    const medUpd = { tooltip: { signal: tooltipSig } };
    medUpd[PC] = { scale: 'primary', field: 'label', offset: { scale: 'primary', band: 0.5 } };
    medUpd[axesConfig.primary.range] = { scale: 'primary', band: 0.5 };
    medUpd[S] = { scale: 'secondary', field: 'median' };
    const lowOutUpd = { tooltip: { signal: tooltipSig } };
    lowOutUpd[PC] = { scale: 'primary', field: 'label', offset: { scale: 'primary', band: 0.5 } };
    lowOutUpd[SC] = { scale: 'secondary', field: 'lowOutlier' };
    const highOutUpd = { tooltip: { signal: tooltipSig } };
    highOutUpd[PC] = { scale: 'primary', field: 'label', offset: { scale: 'primary', band: 0.5 } };
    highOutUpd[SC] = { scale: 'secondary', field: 'highOutlier' };
    const outlierEnter = {
      shape: { value: 'M -1 -1 L 1 1 M 1 -1 L -1 1' },
      fill: { value: color },
      fillOpacity: { value: 0.25 },
      stroke: { value: color },
      strokeWidth: { value: 2 },
      size: { scale: 'primary', band: 1 },
    };
    const marks: any[] = [
      {
        type: 'group',
        name: 'clip',
        clip: true,
        encode: { enter: clipEnter },
        marks: [
          { type: 'rect', from: { data: 'table' }, name: 'whiskers', encode: { enter: whiskerEnter, update: whiskerUpd } },
          { type: 'rect', from: { data: 'table' }, name: 'minTicks', encode: { enter: minTickEnter, update: minTickUpd } },
          { type: 'rect', from: { data: 'table' }, name: 'maxTicks', encode: { enter: maxTickEnter, update: maxTickUpd } },
          {
            type: 'rect',
            from: { data: 'table' },
            name: 'IQRs',
            encode: {
              enter: {
                fill: { value: color },
                fillOpacity: { value: 0.5 },
                stroke: { value: color },
                strokeWidth: { value: 2 },
                cornerRadius: { value: 4 },
              },
              update: iqrUpd,
            },
          },
          { type: 'rect', from: { data: 'table' }, name: 'medians', encode: { enter: medEnter, update: medUpd } },
          { type: 'symbol', from: { data: 'lowOutliers' }, name: 'lowOutlierMarks', encode: { enter: outlierEnter, update: lowOutUpd } },
          { type: 'symbol', from: { data: 'highOutliers' }, name: 'highOutlierMarks', encode: { enter: outlierEnter, update: highOutUpd } },
        ],
      },
    ];
    const secAxisType = axesConfig.secondary.dir === 'x' ? wOpts['x-axis-type'] : wOpts['y-axis-type'];
    const scales: any[] = [
      {
        name: 'primary',
        type: 'band',
        range: axesConfig.primary.range,
        domain: { data: 'table', field: 'label' },
        padding: 0.2,
      },
      Object.assign(
        {
          name: 'secondary',
          range: axesConfig.secondary.range,
          nice: true,
          zero: false,
          domain: [{ signal: 'minValue' }, { signal: 'maxValue' }],
          domainMin: minVal,
          domainMax: maxVal,
        },
        secAxisType
      ),
    ];
    const axisLabels = { x: wOpts['x-axis'], y: wOpts['y-axis'] };
    const axes: any[] = [
      { orient: axesConfig.primary.axes, scale: 'primary', zindex: 1, title: axisLabels[axesConfig.primary.dir] },
      { orient: axesConfig.secondary.axes, scale: 'secondary', zindex: 1, grid: false, title: axisLabels[axesConfig.secondary.dir] },
      { orient: axesConfig.secondary.axes, scale: 'secondary', zindex: 0, grid: true, ticks: false, labels: false },
    ];
    vegaPrepareAxisForOffsets(axes[horizontal ? 1 : 0], signals);
    return {
      $schema: 'https://vega.github.io/schema/vega/v6.json',
      description: wOpts.title,
      title: wOpts.title ? { text: { signal: 'titleText' } } : undefined,
      width: wOpts.width,
      height: wOpts.height,
      padding: 0,
      autosize: 'fit',
      background: wOpts.backgroundColor,
      data: data,
      signals: signals,
      scales: scales,
      axes: axes,
      marks: marks,
      config: VEGA_FONT_CONFIG,
    };
  }

  function buildHistogramSpec(wOpts, dRec) {
    const vals = rt.toArray(chartRecGet(dRec, 'vals'));
    const binWidth = chartOptNum(chartRecGet(dRec, 'bin-width'), undefined);
    const maxNumBins = wOpts['num-bins'] ?? chartOptNum(chartRecGet(dRec, 'max-num-bins'), undefined);
    const xMinValue = wOpts['x-min'] ?? wOpts.min;
    const xMaxValue = wOpts['x-max'] ?? wOpts.max;
    const yMinValue = wOpts['y-min'];
    const yMaxValue = wOpts['y-max'];
    const color = chartOptColor(chartRecGet(dRec, 'color'), VEGA_DEFAULT_COLORS[0]);
    const rawValues = vals.map(function(v) {
      const imgInfo = chartImageOptInfo(chartRecGet(v, 'image'));
      return {
        label: String(chartRecGet(v, 'label') || ''),
        value: numToFloat(chartRecGet(v, 'value')),
        image: imgInfo ? imgInfo.canvas : undefined,
      };
    });
    const data: any[] = [
      {
        name: 'rawTable',
        values: rawValues,
        transform: <any[]>[
          { type: 'extent', field: 'value', signal: 'dataRange' },
          {
            type: 'bin',
            field: 'value',
            extent: {
              signal: binWidth
                ? '[dataRange[0], (dataRange[1] + binWidth) * (1 + 1e-15)]'
                : 'dataRange[0] == dataRange[1] ? [dataRange[0] - 0.5, dataRange[1] + 0.5] : dataRange',
            },
            maxbins: maxNumBins,
            step: binWidth ? { signal: 'binWidth' } : undefined,
            nice: true,
          },
          {
            type: 'stack',
            groupby: ['bin0', 'bin1'],
            sort: { field: 'value' },
            offset: 'zero',
            as: ['y0', 'y1'],
          },
        ],
      },
      {
        name: 'summaryTable',
        source: 'rawTable',
        transform: <any[]>[
          { type: 'filter', expr: '!showIndividualBoxes' },
          {
            type: 'aggregate',
            groupby: ['bin0', 'bin1'],
            ops: ['min', 'max', 'count'],
            fields: ['y0', 'y1', 'y0'],
            as: ['y0', 'y1', 'count'],
          },
        ],
      },
      {
        name: 'table',
        source: 'rawTable',
        transform: <any[]>[{ type: 'filter', expr: 'showIndividualBoxes' }],
      },
      {
        name: 'images',
        source: 'table',
        transform: <any[]>[{ type: 'filter', expr: 'isValid(datum.image)' }],
      },
    ];
    const signals: any[] = [
      { name: 'boxHeight', update: 'height / max(1, abs(domain("countScale")[0] - domain("countScale")[1]))' },
      { name: 'showIndividualBoxes', update: 'boxHeight >= 5' },
      { name: 'binWidth', update: String(binWidth ?? 0) },
      { name: 'xMinValue', value: xMinValue },
      { name: 'xMaxValue', value: xMaxValue },
      { name: 'yMinValue', value: yMinValue },
      { name: 'yMaxValue', value: yMaxValue },
    ];
    const rangeFmt = '"[" + trim(format(datum.bin0, "5~f")) + ", " + trim(format(datum.bin1, "5~f")) + "]"';
    const perItemTooltip = '{ title: datum.label, Range: ' + rangeFmt + ', Value: datum.value }';
    const summaryTooltip = "{ title: ['Too many items to', 'display separately'], Range: " + rangeFmt + ', Items: datum.count }';
    const marks: any[] = [
      {
        type: 'rect',
        name: 'blocks',
        from: { data: 'table' },
        encode: {
          enter: {
            x: { scale: 'binScale', field: 'bin0', offset: 0.5 },
            x2: { scale: 'binScale', field: 'bin1', offset: -0.5 },
            y: { scale: 'countScale', field: 'y0', offset: -0.5 },
            y2: { scale: 'countScale', field: 'y1', offset: 0.5 },
            fill: [
              { test: 'isValid(datum.image)', value: 'transparent' },
              { value: color },
            ],
            tooltip: { signal: perItemTooltip },
          },
        },
      },
      {
        type: 'image',
        from: { data: 'images' },
        encode: {
          enter: {
            x: { scale: 'binScale', field: 'bin0' },
            x2: { scale: 'binScale', field: 'bin1' },
            y: { scale: 'countScale', field: 'y0' },
            y2: { scale: 'countScale', field: 'y1' },
            image: { field: 'image' },
            aspect: { value: false },
            tooltip: { signal: perItemTooltip },
          },
        },
      },
      {
        type: 'rect',
        name: 'summaryBlocks',
        from: { data: 'summaryTable' },
        encode: {
          enter: {
            x: { scale: 'binScale', field: 'bin0', offset: 0.5 },
            x2: { scale: 'binScale', field: 'bin1', offset: -0.5 },
            y: { scale: 'countScale', field: 'y0', offset: -0.5 },
            y2: { scale: 'countScale', field: 'y1', offset: 0.5 },
            fill: { value: color },
            tooltip: { signal: summaryTooltip },
          },
        },
      },
    ];
    const scales: any[] = [
      {
        name: 'binScale',
        type: 'linear',
        range: 'width',
        zero: false,
        domain: { data: 'rawTable', fields: ['bin0', 'bin1'] },
        domainMin: { signal: 'xMinValue' },
        domainMax: { signal: 'xMaxValue' },
      },
      Object.assign(
        {
          name: 'countScale',
          range: 'height',
          zero: true,
          domain: { data: 'rawTable', field: 'y1' },
          domainMax: { signal: 'yMaxValue' },
        },
        wOpts['y-axis-type']
      ),
    ];
    const axes: any[] = [
      {
        orient: 'bottom',
        scale: 'binScale',
        zindex: 1,
        title: wOpts['x-axis'],
        format: '.16~r',
        values: binWidth
          ? { signal: "sequence(floor(domain('binScale')[0] / binWidth) * binWidth, domain('binScale')[1] + binWidth, binWidth)" }
          : undefined,
      },
      { orient: 'left', scale: 'countScale', grid: true, title: wOpts['y-axis'] },
    ];
    vegaPrepareAxisForOffsets(axes[0], signals);
    return {
      $schema: 'https://vega.github.io/schema/vega/v6.json',
      description: wOpts.title,
      title: wOpts.title ? { text: { signal: 'titleText' } } : undefined,
      width: wOpts.width,
      height: wOpts.height,
      padding: 0,
      autosize: 'fit',
      background: wOpts.backgroundColor,
      data: data,
      signals: signals,
      scales: scales,
      axes: axes,
      marks: marks,
      config: VEGA_FONT_CONFIG,
    };
  }

  function buildDotChartSpec(wOpts, dRec) {
    const color = chartOptColor(chartRecGet(dRec, 'color'), VEGA_DEFAULT_COLORS[0]);
    const pointSize = numToFloat(chartRecGet(dRec, 'point-size') || 8);
    const autosizeImage = Boolean(chartRecGet(dRec, 'useImageSizes'));
    const points = rt.toArray(chartRecGet(dRec, 'ps'));
    const xMinValue = wOpts['x-min'] ?? wOpts.min;
    const xMaxValue = wOpts['x-max'] ?? wOpts.max;
    const rawValues = points.map(function(p) {
      const imgInfo = chartImageOptInfo(chartRecGet(p, 'image'));
      return {
        label: String(chartRecGet(p, 'label') || ''),
        value: numToFloat(chartRecGet(p, 'value')),
        image: imgInfo ? imgInfo.canvas : undefined,
        imageOffsetX: imgInfo ? imgInfo.offsetX : undefined,
        imageOffsetY: imgInfo ? imgInfo.offsetY : undefined,
      };
    });
    const data: any[] = [
      {
        name: 'rawTable',
        values: rawValues,
        transform: <any[]>[{ type: 'extent', field: 'value', signal: 'dataRange' }],
      },
      {
        name: 'binnedRawTable',
        source: 'rawTable',
        transform: <any[]>[
          { type: 'formula', as: 'binNum', expr: 'binSize == 0 ? 0 : floor((datum.value - dataRange[0]) / binSize)' },
          { type: 'formula', as: 'bin0', expr: 'datum.binNum * binSize + dataRange[0]' },
          { type: 'formula', as: 'bin1', expr: 'datum.bin0 + binSize' },
          { type: 'stack', groupby: ['binNum'], offset: 'zero', as: ['y0', 'y1'] },
        ],
      },
      {
        name: 'binnedTable',
        source: 'binnedRawTable',
        transform: <any[]>[{ type: 'filter', expr: '!isValid(datum.image)' }],
      },
      {
        name: 'binnedImages',
        source: 'binnedRawTable',
        transform: <any[]>[{ type: 'filter', expr: 'isValid(datum.image)' }],
      },
    ];
    const signals: any[] = [
      { name: 'dotSize', value: pointSize },
      { name: 'binSize', update: 'abs(dotSize * (domain("binScale")[1] - domain("binScale")[0]) / max(1, (range("binScale")[1] - range("binScale")[0])))' },
      { name: 'actualDotSize', update: 'scale("dotScale", 0) - scale("dotScale", 1)' },
      { name: 'headspace', value: '0.25' },
      { name: 'wrapMaxY', update: 'max(1, floor(domain("dotScale")[1] * (1 - headspace)))' },
      { name: 'xMinValue', value: xMinValue },
      { name: 'xMaxValue', value: xMaxValue },
    ];
    const scales: any[] = [
      {
        name: 'binScale',
        type: 'linear',
        zero: false,
        range: { signal: '[0, width - dotSize / 2]' },
        domain: { data: 'rawTable', field: 'value' },
        domainMin: { signal: 'xMinValue' },
        domainMax: { signal: 'xMaxValue' },
      },
      Object.assign(
        {
          name: 'dotScale',
          zero: true,
          range: { signal: '[height, dotSize / 2]' },
          domain: { signal: '[0, max(1, floor(height / max(1, dotSize)))]' },
        },
        wOpts['y-axis-type']
      ),
    ];
    const axes: any[] = [
      { orient: 'bottom', scale: 'binScale', zindex: 1, title: wOpts['x-axis'], format: '.16~r' },
      { orient: 'bottom', scale: 'binScale', zindex: 0, grid: true, ticks: false, labels: false },
      { orient: 'left', scale: 'dotScale', grid: false, ticks: false, labels: false, title: wOpts['y-axis'], zindex: 1 },
    ];
    vegaPrepareAxisForOffsets(axes[0], signals);
    const marks: any[] = [
      {
        type: 'symbol',
        name: 'dots',
        from: { data: 'binnedTable' },
        encode: {
          enter: {
            shape: { value: 'circle' },
            fillOpacity: { value: 0.5 },
            size: { signal: 'dotSize * dotSize' },
            fill: { value: color },
            stroke: { value: 'white' },
            strokeWidth: { value: 0.25 },
            tooltip: { signal: '{ title: datum.label, Value: datum.value }' },
          },
          update: {
            xc: { scale: 'binScale', field: 'value' },
            yc: { signal: 'scale("dotScale", 0) - actualDotSize * (0.5 + datum.y0 % wrapMaxY)' },
          },
        },
      },
      {
        type: 'image',
        from: { data: 'binnedImages' },
        name: 'ImageMarks',
        encode: {
          enter: {
            width: autosizeImage ? undefined : { value: pointSize },
            height: autosizeImage ? undefined : { value: pointSize },
            image: { field: 'image' },
            tooltip: { signal: '{ title: datum.label, Value: datum.value }' },
          },
          update: {
            xc: { scale: 'binScale', field: 'value' },
            yc: { signal: 'scale("dotScale", 0) - actualDotSize * (0.5 + datum.y0 % wrapMaxY)' },
            align: { value: 'center' },
            baseline: { value: 'middle' },
          },
        },
      },
    ];
    return {
      $schema: 'https://vega.github.io/schema/vega/v6.json',
      description: wOpts.title,
      title: wOpts.title ? { text: { signal: 'titleText' } } : undefined,
      width: wOpts.width,
      height: wOpts.height,
      padding: 0,
      autosize: 'fit',
      background: wOpts.backgroundColor,
      data: data,
      signals: signals,
      scales: scales,
      axes: axes,
      marks: marks,
      config: VEGA_FONT_CONFIG,
    };
  }

  function buildCategoricalDotChartSpec(wOpts, dRec) {
    const colorsList = chartOptColorList(chartRecGet(dRec, 'colors'));
    const color = chartOptColor(chartRecGet(dRec, 'color'), VEGA_DEFAULT_COLORS[0]);
    const autosizeImage = Boolean(chartRecGet(dRec, 'useImageSizes'));
    const points = rt.toArray(chartRecGet(dRec, 'ps'));
    const rawCounts = new Map();
    const fixedPoints = points.map(function(p) {
      const cat = String(chartRecGet(p, 'category') || '');
      const imgInfo = chartImageOptInfo(chartRecGet(p, 'image'));
      return {
        label: String(chartRecGet(p, 'label') || ''),
        category: cat,
        value: 0,
        count: 0,
        image: imgInfo ? imgInfo.canvas : undefined,
        imageOffsetX: imgInfo ? imgInfo.offsetX : undefined,
        imageOffsetY: imgInfo ? imgInfo.offsetY : undefined,
      };
    });
    for (let i = 0; i < fixedPoints.length; i++) {
      const pt = fixedPoints[i];
      const cur = rawCounts.get(pt.category) || 0;
      pt.value = cur;
      rawCounts.set(pt.category, cur + 1);
    }
    for (let i = 0; i < fixedPoints.length; i++) {
      fixedPoints[i].count = rawCounts.get(fixedPoints[i].category) || 0;
    }
    const counts = Array.from(rawCounts.entries())
      .map(function(kv) { return { category: kv[0], count: kv[1] }; })
      .sort(function(a, b) { return a.category < b.category ? -1 : a.category > b.category ? 1 : 0; });
    const data: any[] = [
      {
        name: 'rawDotsData',
        values: fixedPoints,
        transform: <any[]>[
          { type: 'collect', sort: { field: 'category' } },
          { type: 'extent', field: 'value', signal: 'rawDotExtent' },
        ],
      },
      {
        name: 'dotsData',
        source: 'rawDotsData',
        transform: <any[]>[{ type: 'filter', expr: '!isValid(datum.image)' }],
      },
      {
        name: 'imagesData',
        source: 'rawDotsData',
        transform: <any[]>[{ type: 'filter', expr: 'isValid(datum.image)' }],
      },
      {
        name: 'bars',
        values: counts,
      },
    ];
    const signals: any[] = [
      { name: 'dotSize', update: "0.8 * abs(scale('secondary', 1) - scale('secondary', 0))" },
      {
        name: 'hoveredCategory',
        update: 'false',
        on: [
          {
            events: [
              { markname: 'blocks', type: 'mouseover' },
              { markname: 'DotMarks', type: 'mouseover' },
              { markname: 'ImageMarks', type: 'mouseover' },
            ],
            force: true,
            update: 'datum.category',
          },
          {
            events: [
              { markname: 'blocks', type: 'mouseout' },
              { markname: 'DotMarks', type: 'mouseout' },
              { markname: 'ImageMarks', type: 'mouseout' },
            ],
            force: true,
            update: 'null',
          },
        ],
      },
    ];
    const scales: any[] = [
      {
        name: 'primary',
        type: 'band',
        range: 'width',
        domain: { data: 'rawDotsData', field: 'category' },
      },
      Object.assign(
        {
          name: 'secondary',
          range: 'height',
          nice: true,
          zero: true,
          domain: { signal: '[0, rawDotExtent[1] + 1]' },
        },
        wOpts['y-axis-type']
      ),
    ];
    if (colorsList.length > 0) {
      scales.push({
        name: 'catColor',
        type: 'ordinal',
        domain: { data: 'rawDotsData', field: 'category' },
        range: colorsList.concat(VEGA_DEFAULT_COLORS),
      });
    }
    const axes: any[] = [
      { orient: 'bottom', scale: 'primary', zindex: 1, title: wOpts['x-axis'] },
      { orient: 'bottom', scale: 'primary', zindex: 0, grid: true, ticks: false, labels: false },
      { orient: 'left', scale: 'secondary', grid: true, ticks: true, labels: true, title: wOpts['y-axis'], zindex: 1 },
    ];
    vegaPrepareAxisForOffsets(axes[0], signals);
    const markTooltip = [
      { test: '!!datum.label', signal: '{ title: datum.label }' },
      { signal: '{ title: datum.category, Count: datum.count }' },
    ];
    const marks: any[] = [
      {
        type: 'rect',
        name: 'blocks',
        from: { data: 'bars' },
        encode: {
          enter: {
            x: { scale: 'primary', field: 'category', offset: { scale: 'primary', band: 0.25 } },
            x2: { scale: 'primary', field: 'category', offset: { scale: 'primary', band: 0.75 } },
            y: { scale: 'secondary', value: 0 },
            y2: { scale: 'secondary', field: 'count' },
            tooltip: { signal: '{ title: datum.category, Count: datum.count }' },
            stroke: { value: 'gray' },
            strokeWidth: { value: 2 },
            fill: { value: 'transparent' },
          },
          update: { opacity: { signal: 'hoveredCategory == datum.category ? 1 : 0' } },
          hover: { opacity: { value: 1 } },
        },
      },
      {
        type: 'symbol',
        name: 'DotMarks',
        from: { data: 'dotsData' },
        encode: {
          enter: {
            shape: { value: 'circle' },
            fillOpacity: { value: colorsList.length > 0 ? 1 : 0.5 },
            fill: colorsList.length > 0 ? { scale: 'catColor', field: 'category' } : { value: color },
            stroke: { value: 'white' },
            strokeWidth: { value: 0.25 },
            tooltip: markTooltip,
            xc: { scale: 'primary', field: 'category', offset: { scale: 'primary', band: 0.5 } },
            yc: { scale: 'secondary', field: 'value', offset: { signal: "scale('secondary', 0.5) - scale('secondary', 0)" } },
            size: { signal: 'dotSize * dotSize' },
          },
        },
      },
      {
        type: 'image',
        from: { data: 'imagesData' },
        name: 'ImageMarks',
        encode: {
          enter: {
            width: autosizeImage ? undefined : { signal: 'dotSize' },
            height: autosizeImage ? undefined : { signal: 'dotSize' },
            image: { field: 'image' },
            tooltip: markTooltip,
          },
          update: {
            xc: { scale: 'primary', field: 'category', offset: { scale: 'primary', band: 0.5 } },
            yc: { scale: 'secondary', signal: 'datum.value', offset: { signal: "scale('secondary', 0.5) - scale('secondary', 0)" } },
            align: autosizeImage ? { value: 'center' } : undefined,
            baseline: autosizeImage ? { value: 'middle' } : undefined,
          },
        },
      },
    ];
    return {
      $schema: 'https://vega.github.io/schema/vega/v6.json',
      description: wOpts.title,
      title: wOpts.title ? { text: { signal: 'titleText' } } : undefined,
      width: wOpts.width,
      height: wOpts.height,
      padding: 0,
      autosize: 'fit',
      background: wOpts.backgroundColor,
      data: data,
      signals: signals,
      scales: scales,
      axes: axes,
      marks: marks,
      config: VEGA_FONT_CONFIG,
    };
  }

  function vegaComputeDomain(vals, fallback) {
    if (!vals || vals.length === 0) return fallback || [-10, 10];
    let lo = vals[0];
    let hi = vals[0];
    for (let i = 1; i < vals.length; i++) {
      if (vals[i] < lo) lo = vals[i];
      if (vals[i] > hi) hi = vals[i];
    }
    return [lo, hi];
  }

  function addVegaCrosshairs(prefix, markNames, signals, marks, color) {
    signals.push(
      {
        name: prefix + 'crosshair',
        update: '{ x: xMinValue, y: yMinValue }',
        on: [
          {
            events: markNames.map(function(name) { return { markname: prefix + name, type: 'click' }; }),
            force: true,
            update: prefix + 'crosshair === datum ? { x: 0, y: 0 } : datum',
          },
        ],
      },
      {
        name: prefix + 'crosshairOpacity',
        update: '0',
        on: [
          {
            events: markNames.map(function(name) { return { markname: prefix + name, type: 'click' }; }),
            force: true,
            update: prefix + 'crosshair === datum ? 1 : 0',
          },
        ],
      }
    );
    marks.push(
      {
        type: 'rule',
        name: prefix + 'vertRule',
        encode: {
          update: {
            x: { scale: 'xscale', signal: prefix + 'crosshair.x' },
            x2: { scale: 'xscale', signal: prefix + 'crosshair.x' },
            y: { signal: "range('yscale')[0]" },
            y2: { signal: "range('yscale')[1]" },
            stroke: { value: color },
            strokeWidth: { value: 1 },
            strokeOpacity: { signal: prefix + 'crosshairOpacity' },
          },
        },
      },
      {
        type: 'rule',
        name: prefix + 'horzRule',
        encode: {
          update: {
            x: { signal: "range('xscale')[0]" },
            x2: { signal: "range('xscale')[1]" },
            y: { scale: 'yscale', signal: prefix + 'crosshair.y' },
            y2: { scale: 'yscale', signal: prefix + 'crosshair.y' },
            stroke: { value: color },
            strokeWidth: { value: 1 },
            strokeOpacity: { signal: prefix + 'crosshairOpacity' },
          },
        },
      }
    );
  }

  function buildScatterSubPlot(wOpts, sRec, cfg) {
    const prefix = cfg.prefix || '';
    const defaultColor = cfg.defaultColor || VEGA_DEFAULT_COLORS[0];
    const color = chartOptColor(chartRecGet(sRec, 'color'), defaultColor);
    const legend = String(chartRecGet(sRec, 'legend') || '') || cfg.legend;
    const pointSize = cfg.overridePointSize !== undefined
      ? cfg.overridePointSize
      : numToFloat(chartRecGet(sRec, 'point-size') || 7);
    const autosizeImage = Boolean(chartRecGet(sRec, 'useImageSizes'));
    const pointshapeType = String(chartRecGet(sRec, 'pointshapeType') || 'circle');
    const pointshapeSides = Math.max(3, Math.round(numToFloat(chartRecGet(sRec, 'pointshapeSides') || 5)));
    const pointshapeDent = numToFloat(chartRecGet(sRec, 'pointshapeDent') || 0.5);
    const trendlineType = chartOptUnwrap(chartRecGet(sRec, 'trendlineType'), null);
    const trendlineColor = chartOptColor(chartRecGet(sRec, 'trendlineColor'), 'green');
    const trendlineWidth = numToFloat(chartRecGet(sRec, 'trendlineWidth') || 3);
    const trendlineOpacity = numToFloat(chartRecGet(sRec, 'trendlineOpacity') || 0.3);
    const trendlineDegree = Math.max(0, Math.round(numToFloat(chartRecGet(sRec, 'trendlineDegree') || 3)));
    const imageScaleFactorX = autosizeImage ? '-datum.imageWidth' : String(-pointSize);
    const imageScaleFactorY = autosizeImage ? '-datum.imageHeight' : String(-pointSize);
    const points = rt.toArray(chartRecGet(sRec, 'ps'));
    const pointValues = points.map(function(p) {
      const imgInfo = chartImageOptInfo(chartRecGet(p, 'image'));
      return {
        label: String(chartRecGet(p, 'label') || ''),
        x: numToFloat(chartRecGet(p, 'x')),
        y: numToFloat(chartRecGet(p, 'y')),
        image: imgInfo ? imgInfo.canvas : undefined,
        imageWidth: imgInfo ? imgInfo.width : undefined,
        imageHeight: imgInfo ? imgInfo.height : undefined,
        imageOffsetX: imgInfo ? imgInfo.offsetX : undefined,
        imageOffsetY: imgInfo ? imgInfo.offsetY : undefined,
      };
    });
    const data: any[] = [
      { name: prefix + 'rawTable', values: pointValues, transform: <any[]>[] },
      {
        name: prefix + 'tableMarkExtents',
        source: prefix + 'rawTable',
        transform: <any[]>[
          {
            type: 'formula',
            as: 'left',
            expr:
              'datum.x + (isValid(datum.image) ? datum.imageOffsetX * ' +
              imageScaleFactorX +
              ' : ' +
              String(-pointSize / 2) +
              ') / ' +
              prefix +
              'rawDomainUnitInPx',
          },
          {
            type: 'formula',
            as: 'right',
            expr:
              'datum.x + (isValid(datum.image) ? (datum.imageOffsetX * ' +
              imageScaleFactorY +
              ' - datum.imageWidth) : ' +
              String(pointSize) +
              ') / ' +
              prefix +
              'rawDomainUnitInPx',
          },
          {
            type: 'formula',
            as: 'top',
            expr:
              'datum.y + (isValid(datum.image) ? datum.imageOffsetY * ' +
              imageScaleFactorY +
              ' : ' +
              String(-pointSize / 2) +
              ') / ' +
              prefix +
              'rawRangeUnitInPx',
          },
          {
            type: 'formula',
            as: 'bot',
            expr:
              'datum.y + (isValid(datum.image) ? (datum.imageOffsetY * ' +
              imageScaleFactorY +
              ' - datum.imageHeight) : ' +
              String(pointSize) +
              ') / ' +
              prefix +
              'rawRangeUnitInPx',
          },
        ],
      },
      {
        name: prefix + 'table',
        source: prefix + 'rawTable',
        transform: <any[]>[{ type: 'filter', expr: '!isValid(datum.image)' }],
      },
      {
        name: prefix + 'images',
        source: prefix + 'rawTable',
        transform: <any[]>[{ type: 'filter', expr: 'isValid(datum.image)' }],
      },
    ];
    const imageWidths = pointValues.map(function(v) { return v.imageWidth; }).filter(function(v) { return v !== undefined; });
    const imageHeights = pointValues.map(function(v) { return v.imageHeight; }).filter(function(v) { return v !== undefined; });
    let imageOverhangX = pointSize;
    let imageOverhangY = pointSize;
    if (imageWidths.length > 0 && !autosizeImage) {
      const dw = vegaComputeDomain(imageWidths, [0, 0]);
      imageOverhangX = dw[1] - dw[0];
      const dh = vegaComputeDomain(imageHeights, [0, 0]);
      imageOverhangY = dh[1] - dh[0];
    }
    const rawDomain = vegaComputeDomain(pointValues.map(function(v) { return v.x; }), [-10, 10]);
    const rawRange = vegaComputeDomain(pointValues.map(function(v) { return v.y; }), [-10, 10]);
    const rawDomainSpan = (rawDomain[1] - rawDomain[0]) || 1;
    const rawRangeSpan = (rawRange[1] - rawRange[0]) || 1;
    const reducedWidth = Math.max(1, wOpts.width - imageOverhangX);
    const rawDomainUnitInPx = reducedWidth / rawDomainSpan;
    const extBounds: any[] = [];
    for (let i = 0; i < pointValues.length; i++) {
      const v = pointValues[i];
      if (!autosizeImage || !v.image) {
        const hd = (pointSize / 2) / rawDomainUnitInPx;
        extBounds.push(v.x - hd, v.x + hd);
      } else {
        const left = v.x - ((v.imageOffsetX ?? 0) * (v.imageWidth ?? 0)) / rawDomainUnitInPx;
        extBounds.push(left, left + (v.imageWidth ?? 0) / rawDomainUnitInPx);
      }
    }
    const domain = vegaComputeDomain(extBounds, rawDomain);
    const signals: any[] = [
      { name: prefix + 'reducedWidth', update: 'max(1, width - ' + String(imageOverhangX) + ')' },
      { name: prefix + 'reducedHeight', update: 'max(1, height - ' + String(imageOverhangY) + ')' },
      { name: prefix + 'rawDomainUnitInPx', update: prefix + 'reducedWidth / ' + String(rawDomainSpan) },
      { name: prefix + 'rawRangeUnitInPx', update: prefix + 'reducedHeight / ' + String(rawRangeSpan) },
      { name: prefix + 'extentLeft', update: 'extent(pluck(data("' + prefix + 'tableMarkExtents"), "left"))' },
      { name: prefix + 'extentRight', update: 'extent(pluck(data("' + prefix + 'tableMarkExtents"), "right"))' },
      { name: prefix + 'extentTop', update: 'extent(pluck(data("' + prefix + 'tableMarkExtents"), "top"))' },
      { name: prefix + 'extentBot', update: 'extent(pluck(data("' + prefix + 'tableMarkExtents"), "bot"))' },
      {
        name: prefix + 'extentX',
        update: pointValues.length > 0
          ? '[min(' + prefix + 'extentLeft[0],' + prefix + 'extentRight[0]), max(' + prefix + 'extentLeft[1],' + prefix + 'extentRight[1])]'
          : '[-10, 10]',
      },
      {
        name: prefix + 'extentY',
        update: pointValues.length > 0
          ? '[min(' + prefix + 'extentTop[0],' + prefix + 'extentBot[0]), max(' + prefix + 'extentTop[1],' + prefix + 'extentBot[1])]'
          : '[-10, 10]',
      },
    ];
    const scales: any[] = [
      Object.assign(
        {
          name: prefix + 'xscale',
          domain: { signal: prefix + 'extentX' },
          range: 'width',
          zero: false,
          nice: true,
        },
        wOpts['x-axis-type']
      ),
      Object.assign(
        {
          name: prefix + 'yscale',
          domain: { signal: prefix + 'extentY' },
          range: 'height',
          zero: false,
          nice: true,
        },
        wOpts['y-axis-type']
      ),
    ];
    const marks: any[] = [];
    addVegaCrosshairs(prefix, ['ImageMarks', 'ShapeMarks'], signals, marks, color);
    if (trendlineType) {
      const methodStr = String(trendlineType);
      data.push(
        {
          name: prefix + 'regression',
          source: prefix + 'rawTable',
          transform: <any[]>[
            {
              type: 'regression',
              method: methodStr,
              order: trendlineDegree,
              x: { field: 'x' },
              y: { field: 'y' },
              as: ['u', 'v'],
            },
          ],
        },
        {
          name: prefix + 'regressionParams',
          source: prefix + 'rawTable',
          transform: <any[]>[
            {
              type: 'regression',
              method: methodStr,
              order: trendlineDegree,
              params: true,
              x: { field: 'x' },
              y: { field: 'y' },
            },
          ],
        }
      );
      const fmtNum = function(exp) { return "trim(format(" + exp + ", '4~f'))"; };
      const regParam = function(idx) { return "data('" + prefix + "regressionParams')[0].coef[" + idx + ']'; };
      let tooltipTitle = "''";
      if (methodStr === 'linear') {
        tooltipTitle = fmtNum(regParam(0)) + " + ' * X + ' + " + fmtNum(regParam(1));
      } else if (methodStr === 'exp') {
        tooltipTitle = fmtNum(regParam(0)) + " + '* e ^ (' + " + fmtNum(regParam(1)) + " + ' * X)'";
      } else if (methodStr === 'poly') {
        const parts: any[] = [];
        for (let k = trendlineDegree; k >= 0; k--) {
          if (k === 0) parts.push(fmtNum(regParam(0)));
          else if (k === 1) parts.push(fmtNum(regParam(1)) + " + ' * X'");
          else parts.push(fmtNum(regParam(k)) + " + ' * X^" + k + "'");
        }
        tooltipTitle = parts.join(" + ' + ' + ");
      }
      const trendSig =
        '{ title: ' +
        JSON.stringify('Trend for ' + legend) +
        ', Trend: ' +
        tooltipTitle +
        ', x: ' +
        fmtNum('datum.u') +
        ', y: ' +
        fmtNum('datum.v') +
        ' }';
      marks.push(
        {
          type: 'line',
          from: { data: prefix + 'regression' },
          name: prefix + 'regressionLine',
          encode: {
            enter: {
              stroke: { value: trendlineColor },
              strokeWidth: { value: trendlineWidth },
              opacity: { value: trendlineOpacity },
              tooltip: { signal: trendSig },
            },
            update: {
              x: { scale: 'xscale', field: 'u' },
              y: { scale: 'yscale', field: 'v' },
            },
          },
        },
        {
          type: 'symbol',
          from: { data: prefix + 'regression' },
          name: prefix + 'regressionSymbols',
          encode: {
            enter: { tooltip: { signal: trendSig } },
            update: {
              x: { scale: 'xscale', field: 'u' },
              y: { scale: 'yscale', field: 'v' },
              stroke: { value: trendlineColor },
              strokeWidth: { value: trendlineWidth },
              size: { value: Math.max(40, trendlineWidth * trendlineWidth) },
              opacity: { value: 0 },
            },
            hover: { opacity: { value: trendlineOpacity } },
          },
        }
      );
    }
    const tooltips: any[] = [
      {
        test: 'datum.label != ""',
        signal: '{ title: ' + JSON.stringify(legend) + ', Label: datum.label, x: datum.x, y: datum.y }',
      },
      { signal: '{ title: ' + JSON.stringify(legend) + ', x: datum.x, y: datum.y }' },
    ];
    marks.push({
      type: 'image',
      from: { data: prefix + 'images' },
      name: prefix + 'ImageMarks',
      encode: {
        enter: {
          width: autosizeImage ? undefined : { value: pointSize },
          height: autosizeImage ? undefined : { value: pointSize },
          image: { field: 'image' },
          tooltip: tooltips,
        },
        update: {
          x: { scale: 'xscale', field: 'x', offset: { signal: imageScaleFactorX + ' * datum.imageOffsetX' } },
          y: { scale: 'yscale', field: 'y', offset: { signal: imageScaleFactorY + ' * datum.imageOffsetY' } },
          stroke: { signal: "hoveredLegend === '" + prefix + "' ? 'white' : '" + color + "'" },
          strokeWidth: { signal: "(hoveredLegend === '" + prefix + "' ? 1 : 0)" },
        },
      },
    });
    if (pointshapeType === 'polygon') {
      const angleBetween = Math.PI / pointshapeSides;
      const firstMidX = (Math.cos(2 * angleBetween) + 1) / 2;
      const firstMidY = Math.sin(2 * angleBetween) / 2;
      const dentRad = pointshapeDent * Math.sqrt(firstMidX * firstMidX + firstMidY * firstMidY);
      const comps: any[] = ['M'];
      for (let k = 0; k < pointshapeSides; k++) {
        const rads = 2 * k * angleBetween;
        if (k !== 0) comps.push('L');
        comps.push(Math.sin(rads), -Math.cos(rads), 'L', dentRad * Math.sin(rads + angleBetween), -dentRad * Math.cos(rads + angleBetween));
      }
      comps.push('Z');
      marks.push({
        type: 'symbol',
        from: { data: prefix + 'table' },
        name: prefix + 'ShapeMarks',
        encode: {
          enter: {
            shape: { value: comps.join(' ') },
            size: { value: pointSize * pointSize },
            strokeWidth: { value: 1 },
            tooltip: tooltips,
          },
          update: {
            x: { scale: 'xscale', field: 'x' },
            y: { scale: 'yscale', field: 'y' },
            fill: { value: color },
            stroke: { value: color },
          },
        },
      });
    } else {
      marks.push({
        type: 'symbol',
        from: { data: prefix + 'table' },
        name: prefix + 'ShapeMarks',
        encode: {
          enter: {
            shape: { value: 'circle' },
            size: { value: pointSize * pointSize },
            fill: { value: color },
            tooltip: tooltips,
          },
          update: {
            x: { scale: 'xscale', field: 'x' },
            y: { scale: 'yscale', field: 'y' },
            fill: { value: color },
            stroke: { signal: "hoveredLegend === '" + prefix + "' ? 'white' : '" + color + "'" },
          },
          hover: { stroke: { value: color } },
        },
      });
    }
    return {
      prefix: prefix,
      color: color,
      legend: legend,
      data: data,
      signals: signals,
      scales: scales,
      marks: marks,
      domain: domain,
      tooltips: tooltips,
    };
  }

  function buildLineSubPlot(wOpts, lRec, cfg) {
    const prefix = cfg.prefix || '';
    const defaultColor = cfg.defaultColor || VEGA_DEFAULT_COLORS[0];
    const lineWidth = numToFloat(chartRecGet(lRec, 'lineWidth') || 2);
    const color = chartOptColor(chartRecGet(lRec, 'color'), defaultColor);
    const ptSize = chartOptNum(chartRecGet(lRec, 'point-size'), 0);
    const curved = String(chartRecGet(lRec, 'curved') || 'none') === 'function';
    const dashed = Boolean(chartRecGet(lRec, 'dashedLine'));
    const dashStyle = rt.toArray(chartRecGet(lRec, 'dashlineStyle')).map(numToFloat);
    const base = buildScatterSubPlot(wOpts, lRec, Object.assign({}, cfg, { overridePointSize: ptSize }));
    const lineEnter: any = {
      stroke: { value: color },
      interpolate: { value: curved ? 'monotone' : 'linear' },
    };
    if (dashed && dashStyle.length > 0) {
      lineEnter.strokeDash = { value: dashStyle };
    }
    base.marks.push({
      type: 'line',
      from: { data: prefix + 'rawTable' },
      name: prefix + 'Line',
      encode: {
        enter: lineEnter,
        update: {
          x: { scale: 'xscale', field: 'x' },
          y: { scale: 'yscale', field: 'y' },
          strokeWidth: { signal: "(hoveredLegend === '" + prefix + "' ? 2 : 1) * " + String(lineWidth) },
        },
        hover: { strokeWidth: { value: 2 * lineWidth } },
      },
    });
    return base;
  }

  function buildIntervalSubPlot(wOpts, iRec, cfg) {
    const prefix = cfg.prefix || '';
    const defaultColor = cfg.defaultColor || VEGA_DEFAULT_COLORS[0];
    const legend = String(chartRecGet(iRec, 'legend') || '') || cfg.legend;
    const dataColor = chartOptColor(chartRecGet(iRec, 'color'), defaultColor);
    const intervalStickWidth = numToFloat(chartRecGet(iRec, 'stick-width') || 1);
    const intervalColor = chartOptColor(chartRecGet(iRec, 'pointer-color'), 'black');
    const pointSize = numToFloat(chartRecGet(iRec, 'point-size') || 4);
    const points = rt.toArray(chartRecGet(iRec, 'ps'));
    const values = points.map(function(p) {
      const imgInfo = chartImageOptInfo(chartRecGet(p, 'image'));
      return {
        label: String(chartRecGet(p, 'label') || ''),
        x: numToFloat(chartRecGet(p, 'x')),
        y: numToFloat(chartRecGet(p, 'y')),
        delta: numToFloat(chartRecGet(p, 'delta')),
        image: imgInfo ? imgInfo.canvas : undefined,
        imageOffsetX: imgInfo ? imgInfo.offsetX : undefined,
        imageOffsetY: imgInfo ? imgInfo.offsetY : undefined,
      };
    });
    const data: any[] = [
      {
        name: prefix + 'rawTable',
        values: values,
        transform: <any[]>[{ type: 'formula', as: 'yprime', expr: 'datum.y - datum.delta' }],
      },
      {
        name: prefix + 'table',
        source: prefix + 'rawTable',
        transform: <any[]>[{ type: 'filter', expr: '!isValid(datum.image)' }],
      },
      {
        name: prefix + 'images',
        source: prefix + 'rawTable',
        transform: <any[]>[{ type: 'filter', expr: 'isValid(datum.image)' }],
      },
      {
        name: prefix + 'yExtents',
        source: prefix + 'rawTable',
        transform: <any[]>[
          {
            type: 'aggregate',
            fields: ['y', 'y', 'yprime', 'yprime'],
            ops: ['min', 'max', 'min', 'max'],
            as: ['ymin', 'ymax', 'yprimemin', 'yprimemax'],
          },
          { type: 'formula', as: 'min', expr: 'min(datum.ymin, datum.yprimemin)' },
          { type: 'formula', as: 'max', expr: 'max(datum.ymax, datum.yprimemax)' },
        ],
      },
    ];
    const domain = vegaComputeDomain(values.map(function(v) { return v.x; }), [-10, 10]);
    const signals: any[] = [
      { name: prefix + 'extentX', update: 'extent(pluck(data("' + prefix + 'rawTable"), "x"))' },
      { name: prefix + 'extentRawY', update: 'extent(pluck(data("' + prefix + 'rawTable"), "y"))' },
      { name: prefix + 'extentPrime', update: 'extent(pluck(data("' + prefix + 'rawTable"), "yprime"))' },
      {
        name: prefix + 'extentY',
        update: values.length > 0
          ? '[data("' + prefix + 'yExtents")[0].min, data("' + prefix + 'yExtents")[0].max]'
          : '[-10, 10]',
      },
    ];
    const scales: any[] = [
      Object.assign(
        {
          name: prefix + 'xscale',
          domain: { signal: prefix + 'extentX' },
          range: 'width',
          nice: false,
          zero: false,
        },
        wOpts['x-axis-type']
      ),
      Object.assign(
        {
          name: prefix + 'yscale',
          domain: { signal: prefix + 'extentY' },
          range: 'height',
          nice: false,
          zero: false,
        },
        wOpts['y-axis-type']
      ),
    ];
    const tooltip = {
      signal: "{ title: datum.label, x: datum.x, y: datum.y, '\u0177': datum.yprime, 'y - \u0177': datum.delta }",
    };
    const marks: any[] = [
      {
        type: 'image',
        from: { data: prefix + 'images' },
        name: prefix + 'ImageMarks',
        encode: {
          enter: {
            width: { value: pointSize },
            height: { value: pointSize },
            image: { field: 'image' },
            tooltip: tooltip,
          },
          update: {
            x: { scale: 'xscale', field: 'x', offset: { signal: String(-pointSize) + ' * datum.imageOffsetX' } },
            y: { scale: 'yscale', field: 'y', offset: { signal: String(-pointSize) + ' * datum.imageOffsetY' } },
            stroke: { signal: "hoveredLegend === '" + prefix + "' ? 'white' : '" + dataColor + "'" },
            strokeWidth: { signal: "(hoveredLegend === '" + prefix + "' ? 1 : 0)" },
          },
        },
      },
      {
        type: 'symbol',
        from: { data: prefix + 'table' },
        name: prefix + 'DataMarks',
        encode: {
          enter: {
            shape: { value: 'circle' },
            size: { value: pointSize * pointSize },
            fill: { value: dataColor },
            tooltip: tooltip,
          },
          update: {
            xc: { scale: 'xscale', field: 'x' },
            yc: { scale: 'yscale', field: 'y' },
            fill: { value: dataColor },
            stroke: { signal: "hoveredLegend === '" + prefix + "' ? 'white' : '" + dataColor + "'" },
          },
        },
      },
      {
        type: 'rule',
        name: prefix + 'IntervalBars',
        from: { data: prefix + 'rawTable' },
        encode: {
          enter: {
            stroke: { value: dataColor },
            strokeWidth: { value: intervalStickWidth },
          },
          update: {
            x: { scale: 'xscale', field: 'x' },
            y: { scale: 'yscale', field: 'y' },
            y2: { scale: 'yscale', field: 'yprime' },
          },
        },
      },
      {
        type: 'symbol',
        from: { data: prefix + 'table' },
        name: prefix + 'IntervalMarks',
        encode: {
          enter: {
            shape: { value: 'circle' },
            size: { value: pointSize * pointSize },
            fill: { value: intervalColor },
            tooltip: tooltip,
          },
          update: {
            xc: { scale: 'xscale', field: 'x' },
            yc: { scale: 'yscale', field: 'yprime' },
            stroke: { signal: "hoveredLegend === '" + prefix + "' ? 'white' : '" + intervalColor + "'" },
          },
        },
      },
    ];
    addVegaCrosshairs(prefix, ['ImageMarks', 'DataMarks'], signals, marks, dataColor);
    return {
      prefix: prefix,
      color: dataColor,
      legend: legend,
      data: data,
      signals: signals,
      scales: scales,
      marks: marks,
      domain: domain,
    };
  }

  async function evalPyretFunctionSamplesIsolated(fnVal: any, sampleXs: number[]) {
    if (typeof fnVal !== 'function') return [];
    const out: { x: number; y: number }[] = [];
    for (let i = 0; i < sampleXs.length; i++) {
      const sx = sampleXs[i];
      const argNum: PNumber = Number.isInteger(sx) ? rt.int(sx) : rt.rough(sx);
      try {
        const ans = await (fnVal as (x: PNumber) => Awaitable<PNumber>)(argNum);
        if (rt.isNumber(ans)) {
          const fy = rt.toFloat(ans);
          if (Number.isFinite(fy)) {
            out.push({ x: sx, y: fy });
          }
        }
      } catch (_err) {}
    }
    return out;
  }

  function buildFunctionSubPlot(wOpts, fRec, cfg) {
    const prefix = cfg.prefix || '';
    const defaultColor = cfg.defaultColor || VEGA_DEFAULT_COLORS[0];
    const legend = String(chartRecGet(fRec, 'legend') || '') || cfg.legend;
    const pointColor = chartOptColor(chartRecGet(fRec, 'color'), defaultColor);
    const fnVal = chartRecGet(fRec, 'fn');
    const preSamples = rt.toArray(chartRecGet(fRec, 'samples'))
      .map(function(pt) {
        return { x: numToFloat(chartRecGet(pt, 'x')), y: numToFloat(chartRecGet(pt, 'y')) };
      })
      .filter(function(pt) { return Number.isFinite(pt.x) && Number.isFinite(pt.y); });
    const data: any[] = [{ name: prefix + 'table', values: preSamples }];
    const signals: any[] = [
      {
        name: prefix + 'extentY',
        update: 'length(data("' + prefix + 'table")) > 0 ? extent(pluck(data("' + prefix + 'table"), "y")) : [-10, 10]',
      },
    ];
    const scales: any[] = [
      Object.assign(
        {
          name: prefix + 'yscale',
          domain: { signal: prefix + 'extentY' },
          range: 'height',
          nice: true,
          zero: false,
        },
        wOpts['y-axis-type']
      ),
    ];
    const tooltip = { signal: '{ title: ' + JSON.stringify(legend) + ', x: datum.x, y: datum.y }' };
    const pointSize = 6;
    const marks: any[] = [
      {
        type: 'symbol',
        from: { data: prefix + 'table' },
        name: prefix + 'Dots',
        encode: {
          enter: {
            shape: { value: 'circle' },
            size: { value: pointSize * pointSize },
            fill: { value: pointColor },
            tooltip: tooltip,
          },
          update: {
            xc: { scale: 'xscale', field: 'x' },
            yc: { scale: 'yscale', field: 'y' },
            stroke: { signal: "hoveredLegend === '" + prefix + "' ? 'white' : '" + pointColor + "'" },
            strokeWidth: { signal: "(hoveredLegend === '" + prefix + "' ? 1 : 0)" },
          },
        },
      },
    ];
    addVegaCrosshairs(prefix, ['Dots'], signals, marks, pointColor);
    return {
      prefix: prefix,
      color: pointColor,
      legend: legend,
      data: data,
      signals: signals,
      scales: scales,
      marks: marks,
      recompute: async function(view, nextWindow) {
        const ns = Math.max(2, Math.round(nextWindow.numSamples));
        const xLo = nextWindow.xMinValue;
        const xHi = nextWindow.xMaxValue;
        const step = (xHi - xLo) / (ns - 1);
        const xs = new Array(ns);
        for (let i = 0; i < ns; i++) xs[i] = xLo + step * i;
        const newVals = await evalPyretFunctionSamplesIsolated(fnVal, xs);
        view.data(prefix + 'table', newVals);
      },
    };
  }

  function buildPlotSpec(wOpts, dRec) {
    const clippedTup = chartRecGet(dRec, 'clipped-domain');
    const clippedDomain = rt.isTuple(clippedTup) && clippedTup.elems.length >= 2
      ? [numToFloat(clippedTup.elems[0]), numToFloat(clippedTup.elems[1])]
      : [-10, 10];
    const scattersRaw = rt.toArray(chartRecGet(dRec, 'scatters'));
    const linesRaw = rt.toArray(chartRecGet(dRec, 'lines'));
    const intervalsRaw = rt.toArray(chartRecGet(dRec, 'intervals'));
    const functionsRaw = rt.toArray(chartRecGet(dRec, 'functions'));
    let plotCounter = 0;
    const nextColor = function() {
      return VEGA_DEFAULT_COLORS[plotCounter++ % VEGA_DEFAULT_COLORS.length];
    };
    const nextPlotLabel = function() {
      return 'Plot ' + String(plotCounter);
    };
    const scatterPlots = scattersRaw.map(function(s, n) {
      const col = nextColor();
      return buildScatterSubPlot(wOpts, s, { prefix: 'scatter' + n, defaultColor: col, legend: nextPlotLabel() });
    });
    const linePlots = linesRaw.map(function(l, n) {
      const col = nextColor();
      return buildLineSubPlot(wOpts, l, { prefix: 'line' + n, defaultColor: col, legend: nextPlotLabel() });
    });
    const intervalPlots = intervalsRaw.map(function(iv, n) {
      const col = nextColor();
      return buildIntervalSubPlot(wOpts, iv, { prefix: 'interval' + n, defaultColor: col, legend: nextPlotLabel() });
    });
    const functionPlots = functionsRaw.map(function(fn, n) {
      const col = nextColor();
      return buildFunctionSubPlot(wOpts, fn, {
        prefix: 'function' + n,
        defaultColor: col,
        legend: nextPlotLabel(),
        domain: clippedDomain,
      });
    });
    const charts: any[] = ([] as any[]).concat(scatterPlots, linePlots, intervalPlots, functionPlots);
    const scales: any[] = [];
    const signals: any[] = [];
    const data: any[] = [];
    for (let i = 0; i < charts.length; i++) {
      const c = charts[i];
      if (c.scales) for (let j = 0; j < c.scales.length; j++) scales.push(c.scales[j]);
      if (c.signals) for (let j = 0; j < c.signals.length; j++) signals.push(c.signals[j]);
      if (c.data) for (let j = 0; j < c.data.length; j++) data.push(c.data[j]);
    }
    const xScales = scales.filter(function(s) { return s.name.endsWith('xscale'); });
    const yScales = scales.filter(function(s) { return s.name.endsWith('yscale'); });
    const unionScaleExpr = function(subScales, fallback) {
      if (subScales.length === 0) return '[' + String(fallback[0]) + ', ' + String(fallback[1]) + ']';
      const d0 = subScales.map(function(s) { return "domain('" + s.name + "')[0]"; });
      const d1 = subScales.map(function(s) { return "domain('" + s.name + "')[1]"; });
      return '[min(' + d0.join(',') + '), max(' + d1.join(',') + ')]';
    };
    const xMinVal = wOpts['x-min'] ?? clippedDomain[0];
    const xMaxVal = wOpts['x-max'] ?? clippedDomain[1];
    const yMinVal = wOpts['y-min'];
    const yMaxVal = wOpts['y-max'];
    signals.push(
      { name: 'xMinValue', value: xMinVal },
      { name: 'xMaxValue', value: xMaxVal },
      { name: 'yMinValue', value: yMinVal },
      { name: 'yMaxValue', value: yMaxVal },
      { name: 'numSamples', value: wOpts['num-samples'] },
      { name: 'xscaleSignal', update: unionScaleExpr(xScales, clippedDomain) },
      { name: 'yscaleSignal', update: unionScaleExpr(yScales, [-10, 10]) }
    );
    scales.push(
      Object.assign(
        {
          name: 'xscale',
          domain: { signal: 'xscaleSignal' },
          range: 'width',
          domainMin: { signal: 'xMinValue' },
          domainMax: { signal: 'xMaxValue' },
          zero: false,
        },
        wOpts['x-axis-type']
      ),
      Object.assign(
        {
          name: 'yscale',
          domain: { signal: 'yscaleSignal' },
          range: 'height',
          domainMin: { signal: 'yMinValue' },
          domainMax: { signal: 'yMaxValue' },
          zero: false,
        },
        wOpts['y-axis-type']
      )
    );
    const axes: any[] = [
      {
        orient: 'bottom',
        scale: 'xscale',
        zindex: 0,
        grid: wOpts['show-grid-lines'],
        gridColor: wOpts.gridlineColor,
        domain: false,
        tickOpacity: 0,
        labelOpacity: 0,
      },
      {
        orient: 'bottom',
        scale: 'xscale',
        zindex: 1,
        title: wOpts['x-axis'],
        domain: false,
        tickOpacity: 0,
        labelOpacity: 0,
      },
      {
        orient: 'bottom',
        scale: 'xscale',
        zindex: 1,
        offset: {
          scale: 'yscale',
          signal: "clamp(0, domain('yscale')[0], domain('yscale')[1])",
          offset: { signal: 'height', mult: -1 },
        },
      },
      {
        orient: 'left',
        scale: 'yscale',
        zindex: 0,
        grid: wOpts['show-grid-lines'],
        gridColor: wOpts.gridlineColor,
        domain: false,
        tickOpacity: 0,
        labelOpacity: 0,
      },
      {
        orient: 'left',
        scale: 'yscale',
        zindex: 1,
        title: wOpts['y-axis'],
        domain: false,
        tickOpacity: 0,
        labelOpacity: 0,
      },
      {
        orient: 'left',
        scale: 'yscale',
        zindex: 1,
        offset: {
          scale: 'xscale',
          mult: -1,
          signal: "clamp(0, domain('xscale')[0], domain('xscale')[1])",
        },
      },
    ];
    vegaPrepareAxisForOffsets(axes[2], signals);
    axes[1].encode = { labels: { update: axes[2].encode.labels.update } };
    const allMarks: any[] = [];
    for (let i = 0; i < charts.length; i++) {
      const cm = charts[i].marks || [];
      for (let j = 0; j < cm.length; j++) allMarks.push(cm[j]);
    }
    const marks: any[] = [
      {
        type: 'group',
        name: 'clip',
        clip: true,
        encode: {
          enter: {
            x: { signal: 'range("xscale")[0]' },
            x2: { signal: 'range("xscale")[1]' },
            y: { signal: 'range("yscale")[0]' },
            y2: { signal: 'range("yscale")[1]' },
          },
        },
        marks: allMarks,
      },
    ];
    const legends: any[] = [];
    if (charts.length > 1) {
      scales.push(
        {
          name: 'legendColor',
          type: 'ordinal',
          domain: charts.map(function(c) { return c.prefix; }),
          range: charts.map(function(c) { return c.color; }),
        },
        {
          name: 'legends',
          type: 'ordinal',
          domain: charts.map(function(c) { return c.prefix; }),
          range: charts.map(function(c) { return c.legend; }),
        }
      );
      legends.push({
        direction: 'horizontal',
        orient: 'bottom',
        columns: 4,
        type: 'symbol',
        fill: 'legendColor',
        symbolType: 'square',
        encode: {
          labels: {
            name: 'legend-labels',
            interactive: true,
            update: { text: { scale: 'legends', field: 'value' }, cursor: { value: 'pointer' } },
          },
          symbols: {
            name: 'legend-symbols',
            interactive: true,
            update: { cursor: { value: 'pointer' } },
          },
        },
      });
      signals.push({
        name: 'hoveredLegend',
        update: 'null',
        on: [
          {
            events: [
              { markname: 'legend-labels', type: 'mouseover' },
              { markname: 'legend-symbols', type: 'mouseover' },
            ],
            force: true,
            update: 'datum.value',
          },
          {
            events: [
              { markname: 'legend-labels', type: 'mouseout' },
              { markname: 'legend-symbols', type: 'mouseout' },
            ],
            force: true,
            update: 'null',
          },
        ],
      });
    } else {
      signals.push({ name: 'hoveredLegend', update: 'null' });
    }
    const addControls = function(view, jqOverlay, winRef) {
      const $ = winRef.$;
      const overlayWidth = 200;
      $(view.container()).css('padding-right', String(overlayWidth + 10) + 'px');
      jqOverlay.css({
        width: String(overlayWidth) + 'px',
        position: 'absolute',
        right: '0px',
        top: '50%',
        transform: 'translateY(-50%)',
        background: 'var(--ui-dialog-default)',
      });
      const makeInputControl = function(label, initValue) {
        const numVal = typeof initValue === 'number' && Number.isFinite(initValue) ? initValue : 0;
        const formatted = numVal.toFixed(5).replace(/\.?0+$/, '');
        const ctrl = $('<input/>', {
          class: 'controller',
          type: 'text',
          placeholder: label,
          width: '100%',
        }).attr('size', 16).val(formatted);
        const wrap = $('<p/>')
          .append($('<label/>', { class: 'controller', text: label + ': ' }))
          .append(ctrl);
        return [wrap, ctrl];
      };
      const xScaleSig = view.signal('xscaleSignal') || [-10, 10];
      const yScaleSig = view.signal('yscaleSignal') || [-10, 10];
      const xMinPair = makeInputControl('x-min', view.signal('xMinValue') ?? xScaleSig[0]);
      const xMaxPair = makeInputControl('x-max', view.signal('xMaxValue') ?? xScaleSig[1]);
      const yMinPair = makeInputControl('y-min', view.signal('yMinValue') ?? yScaleSig[0]);
      const yMaxPair = makeInputControl('y-max', view.signal('yMaxValue') ?? yScaleSig[1]);
      const nsPair = makeInputControl('#samples', wOpts['num-samples']);
      const redrawBtn = $('<button/>', { class: 'controller', text: 'Redraw' }).click(async function() {
        const fields = {
          xMinValue: xMinPair[1],
          xMaxValue: xMaxPair[1],
          yMinValue: yMinPair[1],
          yMaxValue: yMaxPair[1],
          numSamples: nsPair[1],
        };
        const parsed: Record<string, any> = {};
        for (const fk of Object.keys(fields)) {
          const rawStr = String(fields[fk].val() || '').trim();
          const n = Number(rawStr);
          if (!rawStr || !Number.isFinite(n)) {
            fields[fk].addClass('error-bg').removeClass('ok-bg');
            return;
          }
          fields[fk].removeClass('error-bg').addClass('ok-bg');
          parsed[fk] = n;
        }
        if (parsed.xMinValue >= parsed.xMaxValue) {
          fields.xMinValue.addClass('error-bg').removeClass('ok-bg');
          fields.xMaxValue.addClass('error-bg').removeClass('ok-bg');
          return;
        }
        if (parsed.yMinValue >= parsed.yMaxValue) {
          fields.yMinValue.addClass('error-bg').removeClass('ok-bg');
          fields.yMaxValue.addClass('error-bg').removeClass('ok-bg');
          return;
        }
        if (!Number.isInteger(parsed.numSamples) || parsed.numSamples <= 1 || parsed.numSamples > 100000) {
          fields.numSamples.addClass('error-bg').removeClass('ok-bg');
          return;
        }
        for (const fk of Object.keys(parsed)) {
          view.signal(fk, parsed[fk]);
        }
        for (let ci = 0; ci < charts.length; ci++) {
          if (typeof charts[ci].recompute === 'function') {
            await charts[ci].recompute(view, parsed);
          }
        }
        await view.runAsync();
      });
      const controller = $('<div/>');
      jqOverlay.empty();
      jqOverlay.append(controller);
      controller.append(xMinPair[0]).append(xMaxPair[0]).append(yMinPair[0]).append(yMaxPair[0]);
      if (functionPlots.length > 0) {
        controller.append(nsPair[0]);
      }
      controller.append(redrawBtn);
    };
    return {
      $schema: 'https://vega.github.io/schema/vega/v6.json',
      description: wOpts.title,
      title: wOpts.title ? { text: { signal: 'titleText' } } : undefined,
      width: wOpts.width,
      height: wOpts.height,
      padding: 0,
      autosize: 'fit',
      background: wOpts.backgroundColor,
      data: data,
      signals: signals,
      scales: scales,
      axes: axes,
      marks: marks,
      legends: legends,
      config: Object.assign({}, VEGA_FONT_CONFIG, {
        legend: Object.assign({}, VEGA_FONT_CONFIG.legend, {
          orient: 'bottom',
          layout: { bottom: { anchor: 'middle' } },
        }),
      }),
      addControls: addControls,
    };
  }

  function buildVegaChartFromRequest(reqVal) {
    const kind = String(chartRecGet(reqVal, 'kind') || '');
    const wOpts = parseChartWindowOptions(chartRecGet(reqVal, 'window'));
    const dRec = chartRecGet(reqVal, 'payload') || chartRecGet(reqVal, 'data');
    let spec;
    if (kind === 'pie-chart') spec = buildPieChartSpec(wOpts, dRec);
    else if (kind === 'bar-chart') spec = buildBarChartSpec(wOpts, dRec);
    else if (kind === 'multi-bar-chart') spec = buildMultiBarChartSpec(wOpts, dRec);
    else if (kind === 'box-plot') spec = buildBoxPlotSpec(wOpts, dRec);
    else if (kind === 'histogram') spec = buildHistogramSpec(wOpts, dRec);
    else if (kind === 'dot-chart') spec = buildDotChartSpec(wOpts, dRec);
    else if (kind === 'categorical-dot-chart') spec = buildCategoricalDotChartSpec(wOpts, dRec);
    else if (kind === 'plot') spec = buildPlotSpec(wOpts, dRec);
    else rt.raise('Unknown chart kind: ' + kind);
    return { spec: spec, width: wOpts.width, height: wOpts.height, windowOpts: wOpts };
  }

  function stringifyVegaSpecClean(spec) {
    return JSON.stringify(
      spec,
      function(k, v) {
        if (k === 'addControls' || k === 'onExit') return undefined;
        if (v && typeof v === 'object' && typeof v.ariaText === 'string') return v.ariaText;
        return v;
      },
      2
    );
  }

  function computeVegaAxisOverlap(view) {
    try {
      const xAxisLabels = view.data('xAxisLabels');
      if (!Array.isArray(xAxisLabels) || xAxisLabels.length === 0) return null;
      let overlapSize = 0;
      for (let i = 0; i < xAxisLabels.length; i++) {
        for (let j = i + 1; j < xAxisLabels.length; j++) {
          if (
            xAxisLabels[i].bounds &&
            xAxisLabels[j].bounds &&
            xAxisLabels[i].bounds.x2 > xAxisLabels[j].bounds.x1
          ) {
            overlapSize = Math.max(overlapSize, j - i);
          }
        }
      }
      return overlapSize + 1;
    } catch (_e) {
      return null;
    }
  }

  function rebuildVegaAxisLabelsSync(view) {
    const cycle = computeVegaAxisOverlap(view);
    if (cycle !== null) {
      try {
        view.signal('xAxisLabelCycleSize', cycle).resize().run();
      } catch (_e) {}
    }
  }

  function rebuildVegaAxisLabelsAsync(view) {
    const cycle = computeVegaAxisOverlap(view);
    if (cycle !== null) {
      try {
        return view.signal('xAxisLabelCycleSize', cycle).resize().runAsync();
      } catch (_e) {}
    }
    return Promise.resolve(view);
  }

  function renderVegaViewToPackedTupleSync(vega, view, targetW, targetH) {
    const w = Math.max(1, Math.round(targetW));
    const h = Math.max(1, Math.round(targetH));
    const outCanvas = rt.image.createCanvas(w, h);
    const externalContext = outCanvas.getContext('2d');
    view.width(w).height(h).signal('titleText', 'spacer').resize().run();
    rebuildVegaAxisLabelsSync(view);
    view.signal('titleText', view.description() || '').resize().run();
    const pad = view.padding();
    const rw = Math.max(1, Math.round((view._viewWidth || w) + pad.left + pad.right));
    const rh = Math.max(1, Math.round((view._viewHeight || h) + pad.top + pad.bottom));
    const ro = [pad.left + view._origin[0], pad.top + view._origin[1]];
    if (outCanvas.width !== rw) outCanvas.width = rw;
    if (outCanvas.height !== rh) outCanvas.height = rh;
    const HeadlessCtr = vega.renderModule('canvas').headless;
    const renderer = new HeadlessCtr(view.loader());
    renderer
      .initialize(null, rw, rh, ro, 1, { externalContext: externalContext, type: 'png' })
      .background(view.background())
      .render(view._scenegraph.root);
    const cw = outCanvas.width;
    const ch = outCanvas.height;
    const imgData = externalContext.getImageData(0, 0, cw, ch);
    const rgba = imgData.data;
    const packed = new Array(cw * ch);
    for (let i = 0; i < cw * ch; i++) {
      const o = i * 4;
      packed[i] = rgba[o] * 16777216 + rgba[o + 1] * 65536 + rgba[o + 2] * 256 + rgba[o + 3];
    }
    return { canvas: outCanvas, tuple: rt.tuple([rt.int(cw), rt.int(ch), rt.rawArray(packed as unknown as PNumber[])]) };
  }

  function renderVegaSpecToPackedTupleSync(spec, width, height) {
    const vega = getVegaLib(rt);
    const cleanSpec = Object.assign({}, spec);
    delete cleanSpec.addControls;
    delete cleanSpec.onExit;
    const view = new vega.View(vega.parse(cleanSpec), { renderer: 'none' });
    const res = renderVegaViewToPackedTupleSync(vega, view, width, height);
    try { view.finalize(); } catch (_e) {}
    return res;
  }

  function openInteractiveVegaModal(built, target, doc, win, restarter) {
    const vega = getVegaLib(rt);
    const $ = win.$;
    const rootEl = doc.createElement('div');
    rootEl.className = 'repl-chart-interactive';
    const chartEl = doc.createElement('div');
    chartEl.style.position = 'relative';
    chartEl.style.display = 'inline-block';
    const overlayEl = doc.createElement('div');
    overlayEl.style.position = 'relative';
    rootEl.appendChild(chartEl);
    rootEl.appendChild(overlayEl);
    let curW = built.width;
    let curH = built.height;
    let tooltipCall: any = undefined;
    if (win.vegaTooltip && typeof win.vegaTooltip.Handler === 'function') {
      const vt = win.vegaTooltip;
      const handler = new vt.Handler({
        formatTooltip: function(value, valueToHtml, maxDepth, baseURL) {
          let ans;
          if (value && typeof value === 'object' && Array.isArray(value.title)) {
            const rest = Object.assign({}, value);
            const titleArr = rest.title;
            delete rest.title;
            const titleStr = '<h2>' + titleArr.map(valueToHtml).join('<br/>') + '</h2>';
            const restStr = vt.formatValue(rest, valueToHtml, maxDepth, baseURL);
            ans = titleStr + restStr;
          } else {
            ans = vt.formatValue(value, valueToHtml, maxDepth, baseURL);
          }
          ans = ans.split('<table></table>').join('');
          ans = ans.split('<table>').join('<table class="pyret-row">');
          ans = ans.split('<td class="value">').join('<td class="value replTextOutput"> ');
          return ans;
        },
      });
      const rawTooltipCall = handler.call;
      const bumpTooltipZIndex = function() {
        const minZ = String(Math.max(15200, vegaModalZIndex + 100));
        if (handler && handler.el && handler.el.style) {
          handler.el.style.zIndex = minZ;
        }
        const tipEl = doc.getElementById('vg-tooltip-element');
        if (tipEl && tipEl.style) {
          tipEl.style.zIndex = minZ;
        }
      };
      bumpTooltipZIndex();
      tooltipCall = function(this: any, ...tArgs: any[]) {
            const r = rawTooltipCall.apply(this, tArgs);
        bumpTooltipZIndex();
        return r;
      };
    }
    const addControlsFn = built.spec.addControls;
    const cleanSpec = Object.assign({}, built.spec);
    delete cleanSpec.addControls;
    delete cleanSpec.onExit;
    const view = new vega.View(vega.parse(cleanSpec), {
      container: chartEl,
      renderer: 'svg',
      hover: true,
      tooltip: tooltipCall,
    });
    view.width(curW).height(curH).signal('titleText', view.description() || '').resize();
    let closed = false;
    let resizeTimer: any = null;
    let jqDiv: any = null;
    const hideVegaTooltip = function() {
      const tip = doc.getElementById('vg-tooltip-element');
      if (tip && tip.classList) tip.classList.remove('visible');
    };
    const destroyDialogOnly = function() {
      if (resizeTimer !== null) {
        clearTimeout(resizeTimer);
        resizeTimer = null;
      }
      hideVegaTooltip();
      if (jqDiv !== null) {
        const ref = jqDiv;
        jqDiv = null;
        try { ref.dialog('destroy'); } catch (_e) {}
      }
      if (rootEl.parentNode) {
        rootEl.parentNode.removeChild(rootEl);
      }
      try { view.finalize(); } catch (_e) {}
    };
    const drawModalView = function(ui?: any) {
      if (closed) return;
      if (ui && ui.size && ui.originalSize) {
        curW = Math.max(80, curW + (ui.size.width - ui.originalSize.width));
        curH = Math.max(80, curH + (ui.size.height - ui.originalSize.height));
        view.width(curW).height(curH).resize();
      }
      view.runAsync()
        .then(function() { return view.resize().runAsync(); })
        .then(function() { return rebuildVegaAxisLabelsAsync(view); })
        .catch(function() {});
    };
    restarter.onCancel(function() {
      closed = true;
      destroyDialogOnly();
    });
    view.runAsync()
      .then(function() { return rebuildVegaAxisLabelsAsync(view); })
      .then(function() {
        if (closed) return;
        if (typeof addControlsFn === 'function') {
          addControlsFn(view, $(overlayEl), win);
        }
        target.appendChild(rootEl);
        jqDiv = $(rootEl);
        jqDiv.dialog({
          title: '   Interactive Chart',
          position: [5, 5],
          bgiframe: true,
          width: 'auto',
          height: 'auto',
          modal: true,
          closeOnEscape: true,
          overlay: { opacity: 0.5, background: 'black' },
          create: function() {
            const titlebar = jqDiv.prev();
            titlebar.find('.ui-dialog-title').css({ 'white-space': 'pre' });
            const lastBtn = titlebar.find("[role='button']:last");
            let left = parseInt(lastBtn.css('left'), 10);
            if (!Number.isFinite(left)) left = 4;
            left += 27;
            $('<button/>')
              .button({ icons: { primary: 'ui-icon-disk' }, text: false })
              .addClass('ui-dialog-titlebar-close')
              .css('left', String(left) + 'px')
              .attr('title', 'Save this chart')
              .attr('alt', 'Save this chart')
              .click(function() {
                Promise.resolve(view.toImageURL('png')).then(function(uri) {
                  const dl = doc.createElement('a');
                  dl.href = uri;
                  dl.download = 'chart.png';
                  dl.click();
                }).catch(function() {});
              })
              .appendTo(titlebar);
          },
          resize: function() {
            if (resizeTimer !== null) clearTimeout(resizeTimer);
            resizeTimer = setTimeout(drawModalView, 100);
          },
          resizeStop: function(_ev, ui) {
            if (resizeTimer !== null) clearTimeout(resizeTimer);
            resizeTimer = setTimeout(drawModalView, 100, ui);
          },
          close: function() {
            if (closed) return;
            closed = true;
            hideVegaTooltip();
            let snapW = curW;
            let snapH = curH;
            const svgEl = chartEl.querySelector('svg');
            if (svgEl && typeof svgEl.getBoundingClientRect === 'function') {
              const bbox = svgEl.getBoundingClientRect();
              if (bbox.width > 10 && bbox.height > 10) {
                snapW = Math.round(bbox.width);
                snapH = Math.round(bbox.height);
              }
            }
            let tupleOut;
            try {
              tupleOut = renderVegaViewToPackedTupleSync(vega, view, snapW, snapH).tuple;
            } catch (err) {
              destroyDialogOnly();
              restarter.error(err);
              return;
            }
            destroyDialogOnly();
            restarter.resume(tupleOut);
          },
        });
        try {
          jqDiv.dialog('widget').draggable({ containment: 'none', scroll: false });
        } catch (_e) {}
        drawModalView();
        const dialogMain = jqDiv.parent();
        dialogMain.css({ 'z-index': vegaModalZIndex + 1 });
        dialogMain.prev().css({ 'z-index': vegaModalZIndex });
        vegaModalZIndex += 2;
        const tipEl = doc.getElementById('vg-tooltip-element');
        if (tipEl && tipEl.style) {
          tipEl.style.zIndex = String(Math.max(15200, vegaModalZIndex + 100));
        }
      })
      .catch(function(err) {
        if (closed) return;
        closed = true;
        destroyDialogOnly();
        restarter.error(err);
      });
  }


    return {
      'chart-spec': (reqVal: unknown): PString => {
        const built = buildVegaChartFromRequest(reqVal);
        return stringifyVegaSpecClean(built.spec);
      },
      'chart-image': (reqVal: unknown): ChartBitmapTuple => {
        const built = buildVegaChartFromRequest(reqVal);
        const rendered = renderVegaSpecToPackedTupleSync(built.spec, built.width, built.height);
        return rendered.tuple;
      },
      'chart-display': (reqVal: unknown): Awaitable<ChartBitmapTuple> => {
        const built = buildVegaChartFromRequest(reqVal);
        const modalSuppressed = rt.host.isModalSuppressed();
        const customChartDisplay =
          rt.host.runtimeOptions && typeof (rt.host.runtimeOptions as any).onChartDisplay === 'function'
            ? (rt.host.runtimeOptions as any).onChartDisplay
            : null;
        if (!modalSuppressed && customChartDisplay !== null && !rt.host.hasVirtualFs) {
          return rt.pause<ChartBitmapTuple>((restarter) => {
            try {
              const vega = getVegaLib(rt);
              customChartDisplay({
                spec: built.spec,
                width: built.width,
                height: built.height,
                vega,
                rebuildAxisLabelsAsync: rebuildVegaAxisLabelsAsync,
                renderSnapshot: (w?: number, h?: number) =>
                  renderVegaSpecToPackedTupleSync(built.spec, w || built.width, h || built.height).tuple,
                renderViewSnapshot: (view: any, w: number, h: number) =>
                  renderVegaViewToPackedTupleSync(vega, view, w, h).tuple,
                resolve: (tup: ChartBitmapTuple) => restarter.resume(tup),
                reject: (err: unknown) => restarter.error(err),
                onCancel: (fn: () => void) => restarter.onCancel(fn),
              });
            } catch (err) {
              restarter.error(err);
            }
          });
        }
        const target = rt.host.getOutputContainer();
        if (!modalSuppressed && target && target.ownerDocument && !rt.host.hasVirtualFs) {
          const doc = target.ownerDocument;
          const win = doc.defaultView || (typeof (globalThis as any).window !== 'undefined' ? (globalThis as any).window : null);
          const hasJqDialog = Boolean(win && win.$ && win.$.fn && typeof win.$.fn.dialog === 'function');
          if (hasJqDialog && rt.rawRuntime) {
            return rt.pause<ChartBitmapTuple>((restarter) => {
              openInteractiveVegaModal(built, target, doc, win, restarter);
            });
          }
          const rendered = renderVegaSpecToPackedTupleSync(built.spec, built.width, built.height);
          rendered.canvas.className = 'pyret-image-canvas';
          target.appendChild(rendered.canvas);
          target.scrollTop = target.scrollHeight;
          return rendered.tuple;
        }
        const rendered = renderVegaSpecToPackedTupleSync(built.spec, built.width, built.height);
        return rendered.tuple;
      },
    };
  },
});

export = chartsVegaModule;
